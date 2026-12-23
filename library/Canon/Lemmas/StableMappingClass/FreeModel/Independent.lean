/-
A system of loops with independent homology classes cuts the free model into one orbit of regions.
-/
import Canon.Lemmas.StableMappingClass.Chord.Additive
import Canon.Lemmas.StableMappingClass.FreeModel.Nonseparating
import Mathlib.Tactic.Linarith

/-!
# Independent systems of loops do not separate

Colour the faces of a polygonal refinement by whether they lie in the orbit of a given region.  The
boundary of the coloured part is null-homologous, so independence of the classes of the loops makes
the colour the same on both sides of every lift, hence constant.

## Main results

* `sum_mul_step_eq_zero`: a colour invariant under the turn is orthogonal to the steps of faces.
* `singleOrbit_of_linearIndependent`.
* `linearIndependent_homClass_map`: invariance under the stabiliser of the relator.
-/

namespace StableMappingClass.FreeModel

open Surface Surface.Johnson Chord

noncomputable section

variable {g : ℕ} {ι : Type*}

attribute [local instance] ribbonLinearOrder

/-- The class of the step across a corner, a function on orbits of corners. -/
def cornerStep (E : Set (Sym2 (FreeGroup (Fin g ⊕ Fin g)))) : CornerOrbit (⊤ : Subgroup
    (FreeGroup (Fin g ⊕ Fin g))) Set.univ E → (Fin g ⊕ Fin g → ℚ) :=
  Quot.lift (fun c => homClass c.1.2 - homClass c.1.1) fun c d ⟨h, _, e⟩ => by
    rw [← e]
    simp

/-- A colour invariant under the turn is orthogonal to the steps: each face closes up. -/
theorem sum_mul_step_eq_zero (hg : 0 < g) {E : Set (Sym2 (FreeGroup (Fin g ⊕ Fin g)))}
    (hE : IsPolygonal (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))) Set.univ E)
    [Fintype (CornerOrbit (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))) Set.univ E)]
    (b : CornerOrbit (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))) Set.univ E → ℚ)
    (hb : ∀ p q, FaceStep (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))) Set.univ E p q → b p = b q) :
    ∑ p, b p • cornerStep E p = 0 := by
  classical
  have hA := (isSurface_freeGroup (g := g) hg).toIsActing
  obtain ⟨τ, hτ⟩ := exists_turnPerm hA hE.toIsSystem hE.hasBoundary
  choose t ht using fun c : {c : (FreeGroup (Fin g ⊕ Fin g)) × (FreeGroup (Fin g ⊕ Fin g)) //
      IsCorner Set.univ E c} =>
    exists_turn hA hE.toIsSystem hE.hasBoundary c.2
  let T : {c : (FreeGroup (Fin g ⊕ Fin g)) × (FreeGroup (Fin g ⊕ Fin g)) // IsCorner Set.univ E c} →
      {c : (FreeGroup (Fin g ⊕ Fin g)) × (FreeGroup (Fin g ⊕ Fin g)) // IsCorner Set.univ E c} :=
    fun c => ⟨t c, (ht c).isCorner hE.toIsSystem⟩
  have hlift : ∀ (k : ℕ) c, (τ ^ k) (Quot.mk _ c) = Quot.mk _ (T^[k] c) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro c
      rw [pow_succ', Equiv.Perm.mul_apply, ih, Function.iterate_succ_apply']
      exact (existsUnique_turnOrbit hA hE.toIsSystem hE.hasBoundary _).unique (hτ _)
        ⟨_, _, rfl, rfl, ht _⟩
  have htel : ∀ (k : ℕ) c, ∑ j ∈ Finset.range k, cornerStep E ((τ ^ j) (Quot.mk _ c)) =
      homClass c.1.2 - homClass (T^[k] c).1.2 := by
    intro k c
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, hlift, Function.iterate_succ_apply']
      have h := (ht (T^[k] c)).1
      simp only [cornerStep, T]
      rw [h]
      abel
  have hwalk : ∀ (k : ℕ) c, Relation.ReflTransGen (Turn E) c.1 (T^[k] c).1 := by
    intro k c
    induction k with
    | zero => exact .refl
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih.tail (ht _)
  have hclosed : ∀ (k : ℕ) c, (τ ^ k) (Quot.mk _ c) = Quot.mk _ c → T^[k] c = c := by
    intro k c h
    rw [hlift, cornerOrbit_mk_eq_iff] at h
    obtain ⟨w, hw, e⟩ := h
    have hsmul : ∀ {d : (FreeGroup (Fin g ⊕ Fin g)) × (FreeGroup (Fin g ⊕ Fin g))},
        Relation.ReflTransGen (Turn E) c.1 d →
        Relation.ReflTransGen (Turn E) (w⁻¹ • c.1.1, w⁻¹ • c.1.2) (w⁻¹ • d.1, w⁻¹ • d.2) := by
      intro d hd
      induction hd with
      | refl => exact .refl
      | tail _ hcd ih => exact ih.tail (hcd.smul hA hE.toIsSystem
          ((⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).inv_mem hw))
    have hstart : Relation.ReflTransGen (Turn E) c.1 (w⁻¹ • c.1.1, w⁻¹ • c.1.2) := by
      have e' : (w⁻¹ • c.1.1, w⁻¹ • c.1.2) = (T^[k] c).1 := by rw [← e]; simp
      rw [e']
      exact hwalk k c
    have h1 := hA.eq_one_of_mapsTo ((hE.finite_cycle c.2).image Prod.fst)
      ((⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).inv_mem hw) (x := c.1.1) ⟨c.1, .refl, rfl⟩
          (Set.mem_univ _) (by
        rintro _ ⟨d, hd, rfl⟩
        exact ⟨_, hstart.trans (hsmul hd), rfl⟩)
    refine Subtype.ext ?_
    rw [inv_eq_one] at h1
    rw [← e, h1]
    simp
  let M := orderOf τ
  have hM : 0 < M := orderOf_pos τ
  have hcycle : ∀ p, ∑ j ∈ Finset.range M, cornerStep E ((τ ^ j) p) = 0 := by
    intro p
    induction p using Quot.ind with
    | mk c => rw [htel, hclosed M c (by simp [M, pow_orderOf_eq_one]), sub_self]
  have hbinv : ∀ (j : ℕ) p, b ((τ ^ j) p) = b p := by
    intro j p
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', Equiv.Perm.mul_apply, ← hb _ _ (hτ _), ih]
  have hsum : (M : ℚ) • ∑ p, b p • cornerStep E p = 0 :=
    calc (M : ℚ) • ∑ p, b p • cornerStep E p
        = ∑ j ∈ Finset.range M, ∑ p, b p • cornerStep E p := by
          rw [Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]
      _ = ∑ j ∈ Finset.range M, ∑ p, b ((τ ^ j) p) • cornerStep E ((τ ^ j) p) :=
          Finset.sum_congr rfl fun j _ => (Equiv.sum_comp (τ ^ j) fun p => b p • cornerStep E
              p).symm
      _ = ∑ p, b p • ∑ j ∈ Finset.range M, cornerStep E ((τ ^ j) p) := by
          simp only [hbinv, Finset.smul_sum]
          exact Finset.sum_comm
      _ = 0 := by simp [hcycle]
  exact (smul_eq_zero.mp hsum).resolve_left (by exact_mod_cast hM.ne')

/-- The classes of an image depend linearly on the classes. -/
theorem exists_linearMap_homClass (φ : (FreeGroup (Fin g ⊕ Fin g)) →* (FreeGroup (Fin g ⊕ Fin g))) :
    ∃ L : (Fin g ⊕ Fin g → ℚ) →ₗ[ℚ] (Fin g ⊕ Fin g → ℚ),
      ∀ w, L (homClass w) = homClass (φ w) := by
  refine ⟨(Pi.basisFun ℚ (Fin g ⊕ Fin g)).constr ℚ fun y => homClass (φ (FreeGroup.of y)),
    fun w => ?_⟩
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of y => rw [homClass_of, ← Pi.basisFun_apply, Module.Basis.constr_basis]
  | inv_of y h => simp only [homClass_inv, map_neg, map_inv, h]
  | mul u v hu hv => simp only [homClass_mul, map_add, map_mul, hu, hv]

/-- An automorphism keeps the independence of classes. -/
theorem linearIndependent_homClass_map (α : MulAut (FreeGroup (Fin g ⊕ Fin g)))
    {x : ι → (FreeGroup (Fin g ⊕ Fin g))}
    (hli : LinearIndependent ℚ fun i => homClass (x i)) :
    LinearIndependent ℚ fun i => homClass (α (x i)) := by
  obtain ⟨L, hL⟩ := exists_linearMap_homClass (g := g) α.symm.toMonoidHom
  refine LinearIndependent.of_comp L ?_
  simpa [Function.comp_def, hL] using hli

/-- Disjoint loops with linearly independent classes cut the free model into one orbit of
regions. -/
theorem singleOrbit_of_linearIndependent [Finite ι] (hg : 0 < g)
    {x : ι → (FreeGroup (Fin g ⊕ Fin g))}
    (hx : IsLoopSystem x) (hli : LinearIndependent ℚ fun i => homClass (x i)) :
    ∀ R R', IsRegion Set.univ (loopChords x) R → IsRegion Set.univ (loopChords x) R' →
      ∃ h ∈ (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))), (h • ·) '' R = R' := by
  classical
  intro R₀ R₁ hR₀ hR₁
  have hQ := isSurface_freeGroup (g := g) hg
  have hA := hQ.toIsActing
  have hS := isSystem_loopChords hx
  obtain ⟨E, hE, hSE, -⟩ := hS.exists_polygonal hQ (isPolygonal_roseSystem hg)
  have hEs := hE.toIsSystem
  have hB := hE.hasBoundary
  have := finite_cornerOrbit hA hEs
  have := Fintype.ofFinite (CornerOrbit (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))) Set.univ E)
  -- the colour
  let P : {c : (FreeGroup (Fin g ⊕ Fin g)) × (FreeGroup (Fin g ⊕ Fin g)) // IsCorner Set.univ E c} →
      Prop := fun c =>
    ∃ h ∈ (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))), CornerIn Set.univ E ((h • ·) '' R₀) c.1
  have hP : ∀ (c : {c : (FreeGroup (Fin g ⊕ Fin g)) × (FreeGroup (Fin g ⊕ Fin g)) // IsCorner
      Set.univ E c}) {T : Set (FreeGroup (Fin g ⊕ Fin g))},
      IsRegion Set.univ (loopChords x) T → CornerIn Set.univ E T c.1 →
      (P c ↔ ∃ h ∈ (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))), (h • ·) '' R₀ = T) := by
    intro c T hT hcT
    refine ⟨fun ⟨h, hh, hc⟩ => ⟨h, hh, CornerIn.unique hQ hEs hB (hR₀.smul hA hS hh) hT hc hcT⟩,
      fun ⟨h, hh, e⟩ => ⟨h, hh, e ▸ hcT⟩⟩
  have hPrel : ∀ c d, CornerRel (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))) Set.univ E c d →
      (P c ↔ P d) := by
    suffices key : ∀ c d, CornerRel (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))) Set.univ E c d → P c
        → P d by
      intro c d hcd
      refine ⟨key c d hcd, key d c ?_⟩
      obtain ⟨w, hw, e⟩ := hcd
      exact ⟨w⁻¹, Subgroup.mem_top _, by rw [← e]; simp⟩
    rintro c d ⟨w, hw, e⟩ ⟨h, hh, hc⟩
    have h' := CornerIn.smul hQ hEs hc hw
    rw [e, Set.image_image] at h'
    simp only [smul_smul] at h'
    exact ⟨w * h, Subgroup.mem_top _, h'⟩
  let b : CornerOrbit (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))) Set.univ E → ℚ :=
    Quot.lift (fun c => if P c then 1 else 0) fun c d h => by simp [hPrel c d h]
  have hturn : ∀ c d : {c : (FreeGroup (Fin g ⊕ Fin g)) × (FreeGroup (Fin g ⊕ Fin g)) // IsCorner
      Set.univ E c}, Turn E c.1 d.1 → (P c ↔ P d) := by
    intro c d ht
    obtain ⟨T, hT, hcT⟩ := exists_cornerIn hQ hS hEs hB hSE c.2
    rw [hP c hT hcT, hP d hT (CornerIn.turn hQ hS hEs hB hSE hT hcT ht)]
  have hb : ∀ p q, FaceStep (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))) Set.univ E p q → b p = b q :=
      by
    rintro _ _ ⟨c, d, rfl, rfl, ht⟩
    simp only [b, hturn c d ht]
  -- reversal of corners
  let rev : CornerOrbit (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))) Set.univ E → CornerOrbit
      (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))) Set.univ E :=
    Quot.lift (fun c => if h : IsCorner Set.univ E (c.1.2, c.1.1) then Quot.mk _ ⟨_, h⟩
      else Quot.mk _ c) fun c d hcd => by
      obtain ⟨w, hw, e⟩ := hcd
      have hiff : IsCorner Set.univ E (c.1.2, c.1.1) ↔ IsCorner Set.univ E (d.1.2, d.1.1) := by
        rw [← e]
        refine ⟨fun h => isCorner_smul hA hEs hw h, fun h => ?_⟩
        simpa using isCorner_smul hA hEs ((⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).inv_mem hw) h
      by_cases h : IsCorner Set.univ E (c.1.2, c.1.1)
      · simp only [h, hiff.mp h, dite_true]
        exact Quot.sound ⟨w, hw, congrArg Prod.swap e⟩
      · simp only [h, mt hiff.mpr h, dite_false]
        exact Quot.sound ⟨w, hw, e⟩
  have hrr : ∀ p, rev (rev p) = p := by
    intro p
    induction p using Quot.ind with
    | mk c =>
      by_cases h : IsCorner Set.univ E (c.1.2, c.1.1)
      · simp [rev, h, c.2]
      · simp [rev, h]
  have hrevstep : ∀ p, cornerStep E (rev p) = -cornerStep E p := by
    intro p
    induction p using Quot.ind with
    | mk c =>
      by_cases h : IsCorner Set.univ E (c.1.2, c.1.1)
      · simp [rev, cornerStep, h]
      · have hn : IsNext Set.univ c.1.2 c.1.1 := by
          by_contra hn
          exact h ⟨Sym2.eq_swap ▸ c.2.1, hn⟩
        have he := (isNext_iff hg).mp hn
        simp only [rev, h, dite_false]
        simp [cornerStep, he]
  have hdiff : ∑ p, (b p - b (rev p)) • cornerStep E p = 0 := by
    have h0 := sum_mul_step_eq_zero hg hE b hb
    have h1 : ∑ p, b (rev p) • cornerStep E p = 0 := by
      rw [← (Equiv.sum_comp (Function.Involutive.toPerm rev hrr) fun p => b (rev p) • cornerStep E
          p)]
      change ∑ p, b (rev (rev p)) • cornerStep E (rev p) = 0
      simp only [hrr, hrevstep, smul_neg, Finset.sum_neg_distrib, h0, neg_zero]
    simp only [sub_smul, Finset.sum_sub_distrib, h0, h1, sub_self]
  -- the corners at the loops
  have hne : ∀ i, homClass (x i) ≠ 0 := fun i => hli.ne_zero i
  have hess : ∀ i, IsEssential Set.univ s((1 : FreeGroup (Fin g ⊕ Fin g)), x i) := fun i =>
    isEssential_loop hg (hx.ne_one i) (fun e => hne i (by rw [e, homClass_surfaceRelator]))
      fun e => hne i (by rw [← neg_eq_zero, ← homClass_inv, e, homClass_surfaceRelator])
  have hmem : ∀ i, s((1 : FreeGroup (Fin g ⊕ Fin g)), x i) ∈ loopChords x := fun i =>
      ⟨1, i, by simp⟩
  have hcor : ∀ i u v, s((1 : FreeGroup (Fin g ⊕ Fin g)), x i) = s(u, v) → IsCorner Set.univ E
      (u, v) := fun i u v e =>
    ⟨e ▸ hSE (hmem i), fun h => by
      obtain ⟨z, hz, hb'⟩ := hess i u v e
      exact h.2.2.2 z hz hb'⟩
  let K : ι × Bool → CornerOrbit (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))) Set.univ E := fun d =>
    if d.2 then Quot.mk _ ⟨(1, x d.1), hcor _ _ _ rfl⟩
    else Quot.mk _ ⟨(x d.1, 1), hcor _ _ _ Sym2.eq_swap⟩
  have hKinj : Function.Injective K := by
    rintro ⟨i, s⟩ ⟨j, t⟩ h
    refine hx.germ_injective ?_
    cases s <;> cases t <;> simp only [K, if_true, Bool.false_eq_true, if_false] at h <;>
      obtain ⟨w, -, e⟩ := (cornerOrbit_mk_eq_iff).mp h <;>
      simp only [smul_eq_mul, mul_one, Prod.ext_iff] at e <;> obtain ⟨e₁, e₂⟩ := e
    · subst e₂; simpa using e₁
    · subst e₂
      rw [germ_false, germ_true]
      exact (eq_inv_of_mul_eq_one_left e₁).symm
    · subst e₁
      rw [germ_false, germ_true]
      exact eq_inv_of_mul_eq_one_right (by simpa using e₂)
    · subst e₁; simpa using e₂
  have hKrev : ∀ i s, rev (K (i, s)) = K (i, !s) := by
    intro i s
    cases s <;> simp [K, rev, hcor i _ _ rfl, hcor i (x i) 1 Sym2.eq_swap]
  -- away from the loops the colour does not change
  have hzero : ∀ p, p ∉ Set.range K → b p = b (rev p) := by
    intro p hp
    induction p using Quot.ind with
    | mk c =>
      by_cases h : IsCorner Set.univ E (c.1.2, c.1.1)
      · by_cases hc : s(c.1.1, c.1.2) ∈ loopChords x
        · obtain ⟨w, i, e⟩ := hc
          refine absurd ?_ hp
          rcases Sym2.eq_iff.mp e with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
          · exact ⟨(i, true), Quot.sound ⟨w, Subgroup.mem_top _,
              Prod.ext (by simp [e₁]) (by simp [e₂])⟩⟩
          · exact ⟨(i, false), Quot.sound ⟨w, Subgroup.mem_top _,
              Prod.ext (by simp [e₁]) (by simp [e₂])⟩⟩
        obtain ⟨T, hT, hcT⟩ := exists_cornerIn hQ hS hEs hB hSE c.2
        obtain ⟨T', hT', hdT'⟩ := exists_cornerIn hQ hS hEs hB hSE h
        obtain rfl := hT.eq_of_pair hT' (hEs.ne _ _ c.2.1) hcT.2.1 hcT.2.2.1 hdT'.2.2.1 hdT'.2.1 hc
        simp [b, rev, h, hP c hT hcT, hP ⟨_, h⟩ hT hdT']
      · simp [rev, h]
  have hcoef : ∀ i, b (K (i, true)) = b (K (i, false)) := by
    have := Fintype.ofFinite ι
    have hsum : ∑ d : ι × Bool, (b (K d) - b (rev (K d))) • cornerStep E (K d) = 0 := by
      rw [← hdiff]
      refine Fintype.sum_of_injective K hKinj _ _ (fun p hp => ?_) fun d => rfl
      rw [hzero p hp, sub_self, zero_smul]
    rw [Fintype.sum_prod_type] at hsum
    have hsum' : ∑ i, (2 * (b (K (i, true)) - b (K (i, false)))) • homClass (x i) = 0 := by
      rw [← hsum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_bool, hKrev, hKrev]
      simp only [Bool.not_true, Bool.not_false]
      simp only [K, cornerStep, if_true, Bool.false_eq_true, if_false, homClass_one, sub_zero,
          zero_sub]
      rw [smul_neg, ← neg_smul, ← add_smul]
      congr 1
      ring
    intro i
    have := Fintype.linearIndependent_iff.mp hli _ hsum' i
    linarith
  have hrevall : ∀ p, b p = b (rev p) := by
    intro p
    by_cases hp : p ∈ Set.range K
    · obtain ⟨⟨i, s⟩, rfl⟩ := hp
      rw [hKrev]
      cases s
      exacts [(hcoef i).symm, hcoef i]
    · exact hzero p hp
  have hall : ∀ c d, P c → P d := by
    have hbd := hE.boundaryChords_subset
    have hrel := rel_of_singleOrbit hQ (hE.isSystem_boundaryChords hA) hE hbd (Setoid.ker P)
      (fun c d h => propext (hturn c d h)) (fun c d hc hdc => ?_)
      (fun c d h => propext (hPrel c d h))
      fun T T' hT hT' => ⟨1, Subgroup.mem_top _, by
        simp [eq_of_isRegion_boundaryChords hT, eq_of_isRegion_boundaryChords hT']⟩
    · exact fun c d hc => (show P c = P d from hrel c d) ▸ hc
    · have h := hrevall (Quot.mk _ c)
      have hcor' : IsCorner Set.univ E (c.1.2, c.1.1) := hdc ▸ d.2
      simp only [rev, hcor', dite_true, b] at h
      have he : (⟨(c.1.2, c.1.1), hcor'⟩ : {c : (FreeGroup (Fin g ⊕ Fin g)) ×
          (FreeGroup (Fin g ⊕ Fin g)) // IsCorner Set.univ E c}) = d :=
        Subtype.ext hdc.symm
      rw [he] at h
      change P c = P d
      by_cases h1 : P c <;> by_cases h2 : P d <;> simp [h1, h2] at h ⊢
  have hcorner : ∀ T, IsRegion Set.univ (loopChords x) T → T ≠ Set.univ →
      ∃ c : {c : (FreeGroup (Fin g ⊕ Fin g)) × (FreeGroup (Fin g ⊕ Fin g)) // IsCorner Set.univ E
          c}, CornerIn Set.univ E T c.1 := by
    intro T hT hne
    obtain ⟨a, ha, a', ha', a'', ha'', h₁, h₂, h₃⟩ :=
      (hT.eq_univ_or_exists_three hQ hS).resolve_left hne
    obtain ⟨p, hp, hp'⟩ := hT.exists_next hQ hS ha ha' h₁.symm
    have hpE : s(p, a) ∈ E := by
      rw [Sym2.eq_swap]
      exact hp'.elim (fun h => hE.boundaryChords_subset ⟨a, p, rfl, h⟩) fun h => hSE h
    obtain ⟨z, hz, hzb⟩ : ∃ z ∈ T, Between p z a := by
      have k1 := hp.2.2.2 a' ha'
      have k2 := hp.2.2.2 a'' ha''
      have k3 := hp.2.2.1
      by_cases hpa : a' = p
      · exact ⟨a'', ha'', by grind [Between]⟩
      · exact ⟨a', ha', by grind [Between]⟩
    exact ⟨⟨(p, a), (cornerIn_of_between hQ hS hEs hB hSE hT hpE hp.2.1 ha hz hzb).1⟩,
      cornerIn_of_between hQ hS hEs hB hSE hT hpE hp.2.1 ha hz hzb⟩
  have hfull : ∀ T T' : Set (FreeGroup (Fin g ⊕ Fin g)), IsRegion Set.univ (loopChords x) T →
      IsRegion Set.univ (loopChords x) T' → T = Set.univ → T = T' := by
    intro T T' hT hT' e
    exact (hT'.eq_of_subset hT.prop (e.symm ▸ Set.subset_univ T')).symm
  by_cases h0 : R₀ = Set.univ
  · exact ⟨1, Subgroup.mem_top _, by simpa using hfull R₀ R₁ hR₀ hR₁ h0⟩
  by_cases h1 : R₁ = Set.univ
  · exact ⟨1, Subgroup.mem_top _, by simpa using (hfull R₁ R₀ hR₁ hR₀ h1).symm⟩
  obtain ⟨c₀, hc₀⟩ := hcorner R₀ hR₀ h0
  obtain ⟨c₁, hc₁⟩ := hcorner R₁ hR₁ h1
  exact (hP c₁ hR₁ hc₁).mp (hall c₀ c₁ ((hP c₀ hR₀ hc₀).mpr ⟨1, Subgroup.mem_top _, by simp⟩))

end

end StableMappingClass.FreeModel
