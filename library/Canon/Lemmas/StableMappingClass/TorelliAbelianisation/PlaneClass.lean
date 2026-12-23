/-
The class of a genus one separating twist as a function of its plane.
-/
import Canon.Lemmas.StableMappingClass.TorelliAbelianisation.PairTransitive
import Canon.Lemmas.StableMappingClass.TorelliAbelianisation.PlaneSeparation
import Canon.Lemmas.StableMappingClass.Torelli.FirstHandles

/-!
# The plane of a separating twist of genus one

The class of the conjugate of the first handle's twist depends only on the symplectic pair into
which the first handle is carried, only on the plane of the pair, and the sum over two orthogonal
planes depends only on their sum.  So these classes are an additive function of planes, and
elements of their span are detected by the quadratic refinements of the form.

## Main definitions and results

* `StableMappingClass.Torelli.planeClass`
* `StableMappingClass.Torelli.planeLaw_planeValue`
* `StableMappingClass.Torelli.eq_one_of_forall_quadratic`
-/

open scoped commutatorElement
open Surface Surface.Johnson
open StableMappingClass.Johnson StableMappingClass.Handles
open StableMappingClass.TorelliAbelianisation (PlaneLaw IsSymplecticFamily)

noncomputable section

namespace StableMappingClass.Torelli

variable {g k n : ℕ}

/-- The twist about one handle conjugates that handle by its commutator. -/
theorem twist_single_apply (i : Fin g) {x : Fin g ⊕ Fin g} (hx : handleOf x = i) :
    twist (single i) (FreeGroup.of x) = MulAut.conj (comm i) (FreeGroup.of x) := by
  obtain ⟨y, rfl⟩ : ∃ y : Fin 1 ⊕ Fin 1, Sum.map (single i) (single i) y = x := by
    rcases x with j | j <;> simp only [handleOf, Sum.elim_inl, Sum.elim_inr, id_eq] at hx <;>
      subst hx
    exacts [⟨.inl 0, rfl⟩, ⟨.inr 0, rfl⟩]
  have hy : single i (Sum.elim id id y) = i := by
    rw [Subsingleton.elim (Sum.elim id id y) 0]; rfl
  have hone : incl (single i) (surfaceRelator 1) =
      skip (single i) i * comm i * (skip (single i) i)⁻¹ := by
    rw [← prefixWord_self, prefixWord_eq_prod le_rfl, List.ofFn_succ, List.ofFn_zero,
      List.prod_singleton, incl_comm]
    rfl
  rw [twist, ext_apply, extHom_of_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul,
    map_mul, map_inv, incl_of, inclGen, hone, hy, MulAut.conj_apply]
  group

/-- The action of an extension along a choice on a chosen vector. -/
theorem action_stabExt (T : Fin k ↪o Fin g) (α : wordStabilizer k) (v : Homology k) :
    wordAction g (stabExt T α) (Finsupp.mapDomain (Sum.map T T) v) =
      Finsupp.mapDomain (Sum.map T T) (wordAction k α v) :=
  Unimodular.homAction_ext_inclVec T α.1 v

/-- An extension fixes the class of the twist about its choice. -/
theorem conj_stabExt_twistClass (T : Fin k ↪o Fin g) (α : wordStabilizer k) :
    conj g (stabExt T α) (twistClass T) = twistClass T :=
  (conj_cls _ _).trans (cls_congr _ _ (twist_conj_ext T α.2))

/-- An extension to the later handles fixes the class of the first handle's twist. -/
theorem conj_succExt_twistClass (ψ : wordStabilizer n) :
    conj (n + 1) (succExt n ψ) (twistClass (single (0 : Fin (n + 1)))) =
      twistClass (single (0 : Fin (n + 1))) := by
  refine (conj_cls (succExt n ψ).2 _).trans (cls_congr _ _ ?_)
  rw [succExt_mul_twist, mul_inv_cancel_right]

/-- The product of conjugations. -/
theorem conj_mul_apply (φ ψ : wordStabilizer g) (x : Ab g) :
    conj g (φ * ψ) x = conj g φ (conj g ψ x) := by
  rw [map_mul]
  rfl

open Classical in
/-- The class of the twist of genus one carried to the pair `a`, `b`. -/
def planeClass (a b : Homology (n + 1)) : Ab (n + 1) :=
  if h : ∃ φ : wordStabilizer (n + 1),
      wordAction (n + 1) φ (vecA 0) = a ∧ wordAction (n + 1) φ (vecB 0) = b
  then conj (n + 1) h.choose (twistClass (single (0 : Fin (n + 1)))) else 1

/-- The class depends only on the pair. -/
theorem conj_twistClass_eq (htr : ∀ k ≤ n, IsPairTransitive k) (φ : wordStabilizer (n + 1)) :
    conj (n + 1) φ (twistClass (single (0 : Fin (n + 1)))) =
      planeClass (wordAction (n + 1) φ (vecA 0)) (wordAction (n + 1) φ (vecB 0)) := by
  have h : ∃ χ : wordStabilizer (n + 1),
      wordAction (n + 1) χ (vecA 0) = wordAction (n + 1) φ (vecA 0) ∧
      wordAction (n + 1) χ (vecB 0) = wordAction (n + 1) φ (vecB 0) := ⟨φ, rfl, rfl⟩
  rw [planeClass, dif_pos h]
  obtain ⟨hA, hB⟩ := h.choose_spec
  generalize h.choose = χ at hA hB ⊢
  obtain ⟨ψ, hψ⟩ := exists_succExt_of_fixed htr (φ := φ⁻¹ * χ)
    (by rw [action_mul_apply, hA, action_inv_apply, LinearEquiv.symm_apply_apply])
    (by rw [action_mul_apply, hB, action_inv_apply, LinearEquiv.symm_apply_apply])
  have e : χ = φ * (φ⁻¹ * χ * (succExt n ψ)⁻¹) * succExt n ψ := by group
  rw [e, conj_mul_apply, conj_succExt_twistClass, conj_mul_apply, conj_eq_one hψ]
  rfl

/-- The elements of the abelianised Torelli group of order at most two. -/
abbrev twoTorsion (g : ℕ) : Subgroup (Ab g) :=
  (powMonoidHom 2 : Ab g →* Ab g).ker

/-- The classes of planes have order at most two. -/
theorem planeClass_mem (h : twistClass (single (0 : Fin (n + 1))) ^ 2 = 1)
    (a b : Homology (n + 1)) : planeClass a b ∈ twoTorsion (n + 1) := by
  rw [planeClass]
  split_ifs
  · rw [MonoidHom.mem_ker, powMonoidHom_apply, ← map_pow, h, map_one]
  · exact one_mem _

/-- The class of a plane, additively in the elements of order at most two. -/
def planeValue (h : twistClass (single (0 : Fin (n + 1))) ^ 2 = 1) (a b : Homology (n + 1)) :
    Additive (twoTorsion (n + 1)) :=
  Additive.ofMul ⟨planeClass a b, planeClass_mem h a b⟩

/-- The class of the twist about a single handle, carried from the first by an exchange. -/
theorem exists_conj_single_one (n : ℕ) : ∃ σ : wordStabilizer (n + 2),
    conj (n + 2) σ (twistClass (single (0 : Fin (n + 2)))) = twistClass (single (1 : Fin (n + 2))) ∧
      wordAction (n + 2) σ (vecA 0) = vecA 1 ∧ wordAction (n + 2) σ (vecB 0) = vecB 1 := by
  obtain ⟨β, hβ, ha, hb, ha', hb'⟩ := exists_exchange_two
  let T : Fin 2 ↪o Fin (n + 2) := firstHandles (Nat.le_add_left 2 n)
  have hT : T 0 = 0 ∧ T 1 = 1 := ⟨Fin.ext rfl, Fin.ext (by simp [T, firstHandles])⟩
  have htwist : β * twist (single (0 : Fin 2)) = twist (single (1 : Fin 2)) * β := by
    refine MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ fun x => ?_)
    simp only [MulEquiv.coe_toMonoidHom, MulAut.mul_apply]
    have hc : β (comm (0 : Fin 2)) = comm 0 * comm 1 * (comm 0)⁻¹ := by
      rw [map_commutatorElement, ha, hb, ← conjugate_commutatorElement]
    have h0 : ∀ x : Fin 2 ⊕ Fin 2, handleOf x ≠ 1 →
        twist (single (1 : Fin 2)) (FreeGroup.of x) = FreeGroup.of x := fun x hx =>
      twist_of_notMem _ (mt mem_range_single.1 hx)
    have h1 : ∀ x : Fin 2 ⊕ Fin 2, handleOf x ≠ 0 →
        twist (single (0 : Fin 2)) (FreeGroup.of x) = FreeGroup.of x := fun x hx =>
      twist_of_notMem _ (mt mem_range_single.1 hx)
    have hA := h0 (.inl 0) (by decide)
    have hB := h0 (.inr 0) (by decide)
    have hA' := twist_single_apply (1 : Fin 2) (x := .inl 1) rfl
    have hB' := twist_single_apply (1 : Fin 2) (x := .inr 1) rfl
    have hc' : twist (single (1 : Fin 2)) (comm 0) = comm 0 := by
      rw [map_commutatorElement, hA, hB]
    revert x
    simp only [Sum.forall, Fin.forall_fin_two]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [twist_single_apply (0 : Fin 2) (x := .inl 0) rfl, MulAut.conj_apply, map_mul, map_mul,
        map_inv, hc]
      change _ * β (genA 0) * _ = twist _ (β (genA 0))
      rw [ha, map_mul, map_mul, map_inv, hc', hA', MulAut.conj_apply]
      group
    · rw [h1 (.inl 1) (by decide)]
      change β (genA 1) = twist _ (β (genA 1))
      rw [ha']
      exact hA.symm
    · rw [twist_single_apply (0 : Fin 2) (x := .inr 0) rfl, MulAut.conj_apply, map_mul, map_mul,
        map_inv, hc]
      change _ * β (genB 0) * _ = twist _ (β (genB 0))
      rw [hb, map_mul, map_mul, map_inv, hc', hB', MulAut.conj_apply]
      group
    · rw [h1 (.inr 1) (by decide)]
      change β (genB 1) = twist _ (β (genB 1))
      rw [hb']
      exact hB.symm
  refine ⟨stabExt T ⟨β, hβ⟩, ?_, ?_, ?_⟩
  · refine (conj_cls _ _).trans (cls_congr _ (twist_mem_wordTorelli _) ?_)
    rw [← hT.1, ← hT.2, ← single_trans T 0, ← single_trans T 1, ← ext_twist, ← ext_twist]
    change ext T β * ext T (twist (single 0)) * (ext T β)⁻¹ = _
    rw [← map_mul, htwist, ← map_inv, ← map_mul, mul_inv_cancel_right]
  · have h := action_stabExt T ⟨β, hβ⟩ (vecA 0)
    rw [show wordAction 2 ⟨β, hβ⟩ (vecA 0) = vecA 1 by
      change homAction 2 β (vecA 0) = _
      rw [show vecA 0 = expo (FreeGroup.of (Sum.inl (0 : Fin 2))) from (expo_of _).symm,
        homAction_expo,
        show β (FreeGroup.of (Sum.inl 0)) = _ from ha]
      simp [commutatorElement_def], Finsupp.mapDomain_single, Finsupp.mapDomain_single] at h
    simpa [hT.1, hT.2] using h
  · have h := action_stabExt T ⟨β, hβ⟩ (vecB 0)
    rw [show wordAction 2 ⟨β, hβ⟩ (vecB 0) = vecB 1 by
      change homAction 2 β (vecB 0) = _
      rw [show vecB 0 = expo (FreeGroup.of (Sum.inr (0 : Fin 2))) from (expo_of _).symm,
        homAction_expo,
        show β (FreeGroup.of (Sum.inr 0)) = _ from hb]
      simp [commutatorElement_def], Finsupp.mapDomain_single, Finsupp.mapDomain_single] at h
    simpa [hT.1, hT.2] using h

/-- The pair of the first two handles gives the sum of two planes. -/
theorem conj_twistClass_pair (htr : ∀ k ≤ n + 2, IsPairTransitive k)
    (φ : wordStabilizer (n + 3)) :
    conj (n + 3) φ (twistClass (firstHandles (Nat.le_add_left 2 (n + 1)))) =
      planeClass (wordAction (n + 3) φ (vecA 0)) (wordAction (n + 3) φ (vecB 0)) *
        planeClass (wordAction (n + 3) φ (vecA 1)) (wordAction (n + 3) φ (vecB 1)) := by
  obtain ⟨σ, hσ, hA, hB⟩ := exists_conj_single_one (n + 1)
  rw [twistClass_two (by omega), map_mul]
  congr 1
  · rw [← conj_twistClass_eq htr]
    exact congrArg (conj (n + 3) φ) (congrArg (fun i => twistClass (single i)) (Fin.ext rfl))
  · rw [← hA, ← hB, ← action_mul_apply, ← action_mul_apply, ← conj_twistClass_eq htr,
      conj_mul_apply, hσ]
    exact congrArg (conj (n + 3) φ)
      (congrArg (fun i => twistClass (single i)) (Fin.ext (by simp [firstHandles])))

/-- The form with the sign for which the first handle is a positive pair. -/
abbrev planeForm (g : ℕ) : LinearMap.BilinForm ℤ (Homology g) :=
  -form

/-- A change of the first handle inside its plane does not change the class. -/
theorem planeClass_change (htr : ∀ k ≤ n + 1, IsPairTransitive k) {a b : Homology (n + 1)}
    (hab : form a b = -1) {p q : Homology 1} (hpq : form p q = -1) :
    planeClass (p (.inl 0) • a + p (.inr 0) • b) (q (.inl 0) • a + q (.inr 0) • b) =
      planeClass a b := by
  have htr' : ∀ k ≤ n, IsPairTransitive k := fun k hk => htr k (hk.trans n.le_succ)
  obtain ⟨φ, rfl, rfl⟩ := htr (n + 1) le_rfl 0 a b hab
  obtain ⟨α, hp, hq⟩ := htr 1 (Nat.le_add_left 1 n) 0 p q hpq
  have key : ∀ (x : Fin 1 ⊕ Fin 1), wordAction (n + 1) (φ * stabExt (single 0) α)
      (Finsupp.single (Sum.map (fun _ => (0 : Fin (n + 1))) (fun _ => 0) x) 1) =
      (wordAction 1 α (Finsupp.single x 1)) (.inl 0) • wordAction (n + 1) φ (vecA 0) +
        (wordAction 1 α (Finsupp.single x 1)) (.inr 0) • wordAction (n + 1) φ (vecB 0) := by
    intro x
    have h := action_stabExt (single (0 : Fin (n + 1))) α (Finsupp.single x 1)
    have e : ∀ y : Fin 1 ⊕ Fin 1, Sum.map (single (0 : Fin (n + 1))) (single (0 : Fin (n + 1))) y =
        Sum.map (fun _ => (0 : Fin (n + 1))) (fun _ => (0 : Fin (n + 1))) y := fun y => by
      rcases y with i | i <;> rw [Subsingleton.elim i 0] <;> rfl
    have hsplit : ∀ v : Homology 1,
        Finsupp.mapDomain (Sum.map (single (0 : Fin (n + 1))) (single 0)) v =
          v (.inl 0) • vecA 0 + v (.inr 0) • vecB 0 := fun v => by
      have hv : v = v (.inl 0) • vecA 0 + v (.inr 0) • vecB 0 := by
        ext y
        rcases y with i | i <;> fin_cases i <;> simp
      conv_lhs => rw [hv]
      simp [Finsupp.mapDomain_add, Finsupp.mapDomain_single, e]
    rw [Finsupp.mapDomain_single, hsplit, e] at h
    rw [action_mul_apply, h, map_add, map_smul, map_smul]
  have hA := key (.inl 0)
  have hB := key (.inr 0)
  simp only [Sum.map_inl, Sum.map_inr] at hA hB
  rw [show (Finsupp.single (Sum.inl (0 : Fin 1)) 1 : Homology 1) = vecA 0 from rfl, hp] at hA
  rw [show (Finsupp.single (Sum.inr (0 : Fin 1)) 1 : Homology 1) = vecB 0 from rfl, hq] at hB
  rw [← conj_twistClass_eq htr' φ, ← hA, ← hB, ← conj_twistClass_eq htr', conj_mul_apply,
    conj_stabExt_twistClass]

/-- **The classes of the planes are an additive function of planes.** -/
theorem planeLaw_planeValue (htr : ∀ k ≤ n + 3, IsPairTransitive k)
    (h : twistClass (single (0 : Fin (n + 3))) ^ 2 = 1) :
    PlaneLaw (planeForm (n + 3)) (planeValue h) := by
  have htr' : ∀ k ≤ n + 2, IsPairTransitive k := fun k hk => htr k (hk.trans (Nat.le_succ _))
  have hneg : ∀ {a b : Homology (n + 3)}, planeForm (n + 3) a b = 1 → form a b = -1 := by
    intro a b hab
    rw [LinearMap.neg_apply, LinearMap.neg_apply] at hab
    omega
  refine PlaneLaw.of_shears (fun v => by simp [Unimodular.form_self]) (fun v => ?_)
    (fun a b hab => ?_) (fun a b hab => ?_) (fun a b c d hab hcd hac had hbc hbd => ?_)
  · refine Additive.toMul.injective (Subtype.ext ?_)
    change (Additive.toMul v).1 * (Additive.toMul v).1 = 1
    rw [← pow_two]
    exact (Additive.toMul v).2
  · refine congrArg Additive.ofMul (Subtype.ext ?_)
    change planeClass a (b + a) = planeClass a b
    conv_rhs => rw [← planeClass_change htr (hneg hab) (p := vecA 0) (q := vecB 0 + vecA 0)
      (by simp [form_single, J_entries])]
    simp [add_comm]
  · refine congrArg Additive.ofMul (Subtype.ext ?_)
    change planeClass (a + b) b = planeClass a b
    conv_rhs => rw [← planeClass_change htr (hneg hab) (p := vecA 0 + vecB 0) (q := vecB 0)
      (by simp [form_single, J_entries])]
    simp
  · refine congrArg Additive.ofMul (Subtype.ext ?_)
    change planeClass a b * planeClass c d = planeClass a (b + c) * planeClass c (d + a)
    simp only [LinearMap.neg_apply, neg_eq_zero] at hac had hbc hbd
    have hsw := (Unimodular.isLattice_form (n + 3)).swap
    obtain ⟨φ, rfl, rfl, rfl, rfl⟩ := exists_action_four (n := n + 1) (htr (n + 3) le_rfl)
      (htr' (n + 2) le_rfl) (hneg hab) (hneg hcd) (by rw [hsw, hac, neg_zero])
      (by rw [hsw, hbc, neg_zero]) (by rw [hsw, had, neg_zero]) (by rw [hsw, hbd, neg_zero])
    obtain ⟨μ, hμA, hμB, hμC, hμD⟩ := exists_action_four (n := 0) (htr 2 (by omega))
      (htr 1 (by omega)) (a := vecA 0) (b := vecB 0 + vecA 1) (c := vecA 1) (d := vecB 1 + vecA 0)
      (by simp [form_single, J_entries]) (by simp [form_single, J_entries])
      (by simp [form_single, J_entries]) (by simp [form_single, J_entries])
      (by simp [form_single, J_entries]) (by simp [form_single, J_entries])
    let T : Fin 2 ↪o Fin (n + 3) := firstHandles (Nat.le_add_left 2 (n + 1))
    have hT : T 0 = 0 ∧ T 1 = 1 := ⟨Fin.ext rfl, Fin.ext (by simp [T, firstHandles])⟩
    have hv : ∀ v : Homology 2, wordAction (n + 3) (φ * stabExt T μ)
        (Finsupp.mapDomain (Sum.map T T) v) =
        wordAction (n + 3) φ (Finsupp.mapDomain (Sum.map T T) (wordAction 2 μ v)) := fun v => by
      rw [action_mul_apply, action_stabExt]
    have h1 := hv (vecA 0)
    have h2 := hv (vecB 0)
    have h3 := hv (vecA 1)
    have h4 := hv (vecB 1)
    simp only [hμA, hμB, hμC, hμD, Finsupp.mapDomain_add, Finsupp.mapDomain_single, Sum.map_inl,
      Sum.map_inr, hT.1, hT.2, map_add] at h1 h2 h3 h4
    have := conj_twistClass_pair htr' (φ * stabExt T μ)
    rw [conj_mul_apply, conj_stabExt_twistClass, conj_twistClass_pair htr', h1, h2, h3, h4] at this
    exact this

/-- The standard family of the handles is symplectic for `planeForm`. -/
theorem isSymplecticFamily_vec (g : ℕ) :
    IsSymplecticFamily (planeForm g) (vecA (g := g)) vecB where
  self i := by simp [form_single, J_entries]
  left_left i j := by simp [form_single, J_entries]
  right_right i j := by simp [form_single, J_entries]
  left_right i j hij := by simp [form_single, J_entries, hij]
  complete v hv := by
    refine Finsupp.ext fun x => ?_
    rcases x with i | i
    · simpa [Unimodular.form_single_inr] using (hv i).2
    · simpa [Unimodular.form_single_inl] using (hv i).1

/-- The twist about the first `k` handles is the separating twist of these handles. -/
theorem twist_firstHandles (hk : k ≤ g) :
    twist (firstHandles hk) = (sepTwist 0 k hk : MulAut (FreeGroup (Fin g ⊕ Fin g))) := by
  rw [← ext_firstHandles_sepTwist hk le_rfl, twist]
  congr 1
  refine MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ fun x => ?_)
  rcases x with i | i
  · have h := (sepTwist_mem (hq := le_refl k) (Nat.zero_le (i : ℕ)) i.isLt).1.1
    simpa [handleA, seg_zero_eq] using h.symm
  · have h := (sepTwist_mem (hq := le_refl k) (Nat.zero_le (i : ℕ)) i.isLt).1.2
    simpa [handleB, seg_zero_eq] using h.symm

/-- The class of a separating twist of the first handles is in the span of the classes of planes,
as are its conjugates. -/
theorem conj_twistClass_firstHandles_mem (htr : ∀ j ≤ n + 3, IsPairTransitive j)
    (hk : k ≤ n + 3) (φ : wordStabilizer (n + 3)) :
    conj (n + 3) φ (twistClass (firstHandles hk)) ∈
      Subgroup.closure {v | ∃ a b, form a b = -1 ∧ planeClass a b = v} := by
  rw [twistClass_eq_prod (by omega), map_prod]
  refine prod_mem fun i _ => ?_
  obtain ⟨σ, hσ, eσ⟩ := exists_conj_ext_eq (show 1 ≤ n + 3 by omega) (single (firstHandles hk i))
  have e : conj (n + 3) ⟨σ, hσ⟩ (twistClass (single (0 : Fin (n + 3)))) =
      twistClass (single (firstHandles hk i)) := by
    refine (conj_cls hσ _).trans (cls_congr _ _ ?_)
    rw [twist, twist, eσ, show single (0 : Fin (n + 3)) = firstHandles (show 1 ≤ n + 3 by omega)
      from RelEmbedding.ext fun j => by rw [Subsingleton.elim j 0]; rfl]
  rw [← e, ← conj_mul_apply, conj_twistClass_eq fun j hj => htr j (hj.trans (Nat.le_succ _))]
  refine Subgroup.subset_closure ⟨_, _, ?_, rfl⟩
  rw [form_action, form_single]
  simp [J_entries]

/-- **Detection.** An element of the abelianised word Torelli group in the span of the classes of
separating twists is trivial if, for every quadratic refinement of the form, it is killed by some
homomorphism with the values of a Birman–Craggs homomorphism on twists of genus one. -/
theorem eq_one_of_forall_quadratic (hg : 3 ≤ g) (htr : ∀ j ≤ g, IsPairTransitive j)
    (hsq : twistClass (single (⟨0, by omega⟩ : Fin g)) ^ 2 = 1) {z : Ab g}
    (hz : z ∈ Subgroup.closure
      {v | ∃ (φ : wordStabilizer g) (j : ℕ) (hj : j ≤ g),
        conj g φ (twistClass (firstHandles hj)) = v})
    (hsep : ∀ q : Homology g → ZMod 2,
      (∀ x y, q (x + y) = q x + q y + (form x y : ZMod 2)) →
        ∃ β : Ab g →* Multiplicative (ZMod 2),
          (∀ φ : wordStabilizer g,
            β (conj g φ (twistClass (single (⟨0, by omega⟩ : Fin g)))) =
              Multiplicative.ofAdd (q (wordAction g φ (vecA ⟨0, by omega⟩)) *
                q (wordAction g φ (vecB ⟨0, by omega⟩)))) ∧
          β z = 1) : z = 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 3 := ⟨g - 3, by omega⟩
  have hn : ∀ j ≤ n + 2, IsPairTransitive j := fun j hj => htr j (hj.trans (Nat.le_succ _))
  replace hz : z ∈ Subgroup.closure {v | ∃ a b, form a b = -1 ∧ planeClass a b = v} := by
    refine (Subgroup.closure_le _).2 ?_ hz
    rintro v ⟨φ, j, hj, rfl⟩
    exact conj_twistClass_firstHandles_mem htr hj φ
  have hP := planeLaw_planeValue htr hsq
  have hz2 : z ∈ twoTorsion (n + 3) := by
    refine (Subgroup.closure_le _).2 ?_ hz
    rintro v ⟨a, b, -, rfl⟩
    exact planeClass_mem hsq a b
  have hzc : Additive.ofMul (⟨z, hz2⟩ : twoTorsion (n + 3)) ∈
      AddSubgroup.closure {v | ∃ a b, planeForm (n + 3) a b = 1 ∧ planeValue hsq a b = v} := by
    suffices hle : Subgroup.closure {v | ∃ a b, form a b = -1 ∧ planeClass a b = v} ≤
        (AddSubgroup.closure
          {v | ∃ a b, planeForm (n + 3) a b = 1 ∧ planeValue hsq a b = v}).toSubgroup'.map
          (twoTorsion (n + 3)).subtype by
      obtain ⟨w, hw, hwz⟩ := hle hz
      have e : w = ⟨z, hz2⟩ := Subtype.ext hwz
      subst e
      exact hw
    rw [Subgroup.closure_le]
    rintro v ⟨a, b, hab, rfl⟩
    refine ⟨⟨planeClass a b, planeClass_mem hsq a b⟩, ?_, rfl⟩
    change planeValue hsq a b ∈ AddSubgroup.closure _
    exact AddSubgroup.subset_closure ⟨a, b, by simp [hab], rfl⟩
  have := hP.eq_zero_of_forall_quadratic
    (TorelliAbelianisation.exists_ne_ne_of_card (by simp)) (isSymplecticFamily_vec (n + 3)) hzc ?_
  · exact congrArg (fun w => (Additive.toMul w).1) this
  intro q hq
  have hcast : ∀ x y, ((planeForm (n + 3) x y : ℤ) : ZMod 2) = (form x y : ZMod 2) := fun x y => by
    simp [ZMod.neg_eq_self_mod_two]
  obtain ⟨β, hβ, hβz⟩ := hsep q fun x y => by rw [hq, hcast]
  refine ⟨MonoidHom.toAdditiveLeft (β.comp (twoTorsion (n + 3)).subtype), fun a b hab => ?_, ?_⟩
  · have hab' : form a b = -1 := by
      rw [LinearMap.neg_apply, LinearMap.neg_apply] at hab
      omega
    obtain ⟨φ, rfl, rfl⟩ := htr (n + 3) le_rfl 0 a b hab'
    change Multiplicative.toAdd (β (planeClass _ _)) = _
    rw [← conj_twistClass_eq hn]
    exact congrArg Multiplicative.toAdd (hβ φ)
  · exact congrArg Multiplicative.toAdd hβz

end StableMappingClass.Torelli
