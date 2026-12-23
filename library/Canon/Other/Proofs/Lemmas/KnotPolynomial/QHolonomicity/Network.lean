import Canon.Other.Proofs.Lemmas.KnotPolynomial.DiagramNetwork
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.Braiding
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.Fusion
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.ComponentVisits

/-!
# The state sum of a diagram coloured by modules

Each component gets a weight module, each edge a basis vector of the module of its component, each
crossing the braiding and each edge into a visit `v` the weight `(-A²) ^ (s v * wt)`; a free
circle gives the trace of `(-A²) ^ wt`. The sum depends only on the isomorphism classes of the
modules and is additive in each component. On the tensor powers of the fundamental module it is
the state sum of the cable, so on irreducible modules it is the Chebyshev combination of these.
-/

open Matrix

namespace Canon.QHolonomicity

variable {K : Type*} [Field K] {D : LinkDiagram}

section Labelling

variable {X Y : D.Component → Type*}

/-- The label on the edge that leaves a visit, for labels of the edges that enter the visits. -/
def after (w : ∀ v, X (D.componentAt v)) (v : Fin D.numCrossings × Bool) : X (D.componentAt v) :=
  D.componentAt_nextVisit v ▸ w (D.nextVisit v)

theorem after_map (f : ∀ i, X i → Y i) (w : ∀ v, X (D.componentAt v)) :
    (after fun v => f _ (w v)) = fun v => f _ (after w v) := by
  have h : ∀ {i j : D.Component} (e : i = j) (x : X i), e ▸ f i x = f j (e ▸ x) := by
    rintro i _ rfl x
    rfl
  exact funext fun v => h _ _

theorem after_bijective : Function.Bijective (after (D := D) (X := X)) := by
  have h : ∀ {i j : D.Component} (e : i = j) (x y : X i), e ▸ x = e ▸ y → x = y := by
    rintro i _ rfl x y hxy
    exact hxy
  refine ⟨fun w w' hw => funext fun u => ?_, fun z => ?_⟩
  · obtain ⟨v, rfl⟩ := D.nextVisit.surjective u
    exact h _ _ _ (congrFun hw v)
  · refine ⟨fun u => (((congrArg D.componentAt (D.nextVisit.apply_symm_apply u)).symm.trans
      (D.componentAt_nextVisit _)).symm ▸ z (D.nextVisit.symm u)), funext fun v => ?_⟩
    have h' : ∀ (v' : Fin D.numCrossings × Bool) (e : D.componentAt v' = D.componentAt
        (D.nextVisit v)) (e' : D.componentAt (D.nextVisit v) = D.componentAt v), v' = v →
        e' ▸ (e ▸ z v') = z v := by
      rintro v' e e' rfl
      generalize D.componentAt (D.nextVisit v') = j at e e'
      subst e
      rfl
    exact h' _ _ _ (D.nextVisit.symm_apply_apply v)

theorem prod_after {R : Type*} [CommMonoid R] (F : ∀ i, X i → Y i → R)
    (w : ∀ v, X (D.componentAt v)) (z : ∀ v, Y (D.componentAt v)) :
    ∏ v, F _ (after w v) (after z v) = ∏ v, F _ (w v) (z v) := by
  have h : ∀ {i j : D.Component} (e : i = j) (x : X i) (y : Y i),
      F j (e ▸ x) (e ▸ y) = F i x y := by
    rintro i _ rfl x y
    rfl
  exact Fintype.prod_equiv D.nextVisit _ _ fun v => h _ _ _

/-- A function that does not change on the way round the link depends on the component only. -/
theorem eq_of_componentAt_eq {γ : Type*} {f : Fin D.numCrossings × Bool → γ}
    (hf : ∀ v, f (D.nextVisit v) = f v) {v v' : Fin D.numCrossings × Bool}
    (h : D.componentAt v = D.componentAt v') : f v = f v' := by
  obtain ⟨n, rfl⟩ := D.exists_iterate_nextVisit h
  clear h
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', hf, ih]

end Labelling

variable (A : Kˣ) (D) (s : Fin D.numCrossings × Bool → ℤ)
variable {ι κ : D.Component → Type*} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
  [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]

/-- The weight of a labelling of the edges by basis vectors of the modules on the components. -/
def networkTerm (M : ∀ i, WeightModule K (ι i)) (w : ∀ v, ι (D.componentAt v)) : K :=
  (∏ c, WeightModule.braiding A (D.isPositive c) (M (D.componentAt (c, true)))
      (M (D.componentAt (c, false))) (w (c, true)) (w (c, false)) (after w (c, true))
      (after w (c, false))) *
    ∏ v, (((-A ^ 2) ^ (s v * (M (D.componentAt v)).wt (w v)) : Kˣ) : K)

/-- The state sum of a diagram with a weight module on each component. -/
def network (M : ∀ i, WeightModule K (ι i)) : K :=
  (∑ w : ∀ v, ι (D.componentAt v), networkTerm D A s M w) *
    ∏ k, (M (Sum.inr k)).circleTrace A

variable {D A s}

theorem braiding_eq_sum {ι₁ ι₂ κ₁ κ₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [DecidableEq ι₂] [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂] (pos : Bool)
    {M : WeightModule K ι₁} {M' : WeightModule K κ₁} {N : WeightModule K ι₂}
    {N' : WeightModule K κ₂} {g : Matrix ι₁ κ₁ K} {f : Matrix κ₁ ι₁ K} {g' : Matrix ι₂ κ₂ K}
    {f' : Matrix κ₂ ι₂ K} (hg : WeightModule.IsHom M' M g) (hgf : g * f = 1)
    (hg' : WeightModule.IsHom N' N g') (hgf' : g' * f' = 1) (u u' : ι₁) (l l' : ι₂) :
    WeightModule.braiding A pos M N u l u' l' = ∑ x : (κ₁ × κ₂) × (κ₁ × κ₂),
      (f x.1.1 u * f' x.1.2 l) *
        (WeightModule.braiding A pos M' N' x.1.1 x.1.2 x.2.1 x.2.2 * (g u' x.2.1 * g' l' x.2.2)) :=
            by
  have h1 : WeightModule.braiding A pos M N u l u' l' =
      ∑ p, f p u * ∑ w, WeightModule.braiding A pos M' N p l w l' * g u' w := by
    calc WeightModule.braiding A pos M N u l u' l'
        = ∑ w, (g * f) w u * WeightModule.braiding A pos M N w l u' l' := by
          simp [hgf, Matrix.one_apply]
      _ = ∑ p, f p u * ∑ w, g w p * WeightModule.braiding A pos M N w l u' l' := by
          simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun w _ => by ring
      _ = _ := by simp only [WeightModule.sum_braiding_upper A pos hg N]
  have h2 : ∀ p w, WeightModule.braiding A pos M' N p l w l' =
      ∑ q, f' q l * ∑ x, WeightModule.braiding A pos M' N' p q w x * g' l' x := by
    intro p w
    calc WeightModule.braiding A pos M' N p l w l'
        = ∑ y, (g' * f') y l * WeightModule.braiding A pos M' N p y w l' := by
          simp [hgf', Matrix.one_apply]
      _ = ∑ q, f' q l * ∑ y, g' y q * WeightModule.braiding A pos M' N p y w l' := by
          simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun w _ => by ring
      _ = _ := by simp only [WeightModule.sum_braiding_lower A pos hg' M']
  simp only [h1, h2, Finset.mul_sum, Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun w _ =>
    Finset.sum_congr rfl fun x _ => by ring

omit [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] in
/-- Labels before and after all visits, as two pairs at each crossing. -/
def crossingLabels :
    (∀ v, κ (D.componentAt v)) × (∀ v, κ (D.componentAt v)) ≃
      ∀ c, (κ (D.componentAt (c, true)) × κ (D.componentAt (c, false))) ×
        (κ (D.componentAt (c, true)) × κ (D.componentAt (c, false))) where
  toFun z c := ((z.1 (c, true), z.1 (c, false)), (z.2 (c, true), z.2 (c, false)))
  invFun x := (fun | (c, true) => (x c).1.1 | (c, false) => (x c).1.2,
    fun | (c, true) => (x c).2.1 | (c, false) => (x c).2.2)
  left_inv z := by
    refine Prod.ext ?_ ?_ <;> funext v <;> obtain ⟨c, _ | _⟩ := v <;> rfl
  right_inv x := rfl

/-- The state sum depends only on the modules up to isomorphism. -/
theorem network_eq_of_isomorphic {M : ∀ i, WeightModule K (ι i)} {N : ∀ i, WeightModule K (κ i)}
    (h : ∀ i, WeightModule.Isomorphic (N i) (M i)) : network D A s M = network D A s N := by
  choose g f hg hgf hfg using h
  let φ : Fin D.numCrossings × Bool → ℤ → K := fun v z => (((-A ^ 2) ^ (s v * z) : Kˣ) : K)
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun k _ => ?_)
  swap
  · simp only [WeightModule.circleTrace]
    calc ∑ x, (((-A ^ 2) ^ (M (Sum.inr k)).wt x : Kˣ) : K)
        = ∑ x, ∑ p, g _ x p * f _ p x * (((-A ^ 2) ^ (N (Sum.inr k)).wt p : Kˣ) : K) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← one_mul (((-A ^ 2) ^ (M (Sum.inr k)).wt x : Kˣ) : K),
            show (1 : K) = (g (Sum.inr k) * f (Sum.inr k)) x x by rw [hgf, one_apply_eq],
            Matrix.mul_apply,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases hp : g (Sum.inr k) x p = 0
          · simp [hp]
          · rw [(hg _).1 x p hp]
      _ = ∑ p, (f (Sum.inr k) * g (Sum.inr k)) p p * (((-A ^ 2) ^ (N (Sum.inr k)).wt p : Kˣ) : K) :=
          by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun p _ => by
            rw [Matrix.mul_apply, Finset.sum_mul]
            exact Finset.sum_congr rfl fun x _ => by ring
      _ = _ := by simp [hfg]
  calc ∑ w, networkTerm D A s M w
      = ∑ w : ∀ v, ι (D.componentAt v), ∑ P : ∀ v, κ (D.componentAt v),
          ∑ Q : ∀ v, κ (D.componentAt v),
            (∏ c, WeightModule.braiding A (D.isPositive c) (N (D.componentAt (c, true)))
              (N (D.componentAt (c, false))) (P (c, true)) (P (c, false)) (Q (c, true))
              (Q (c, false))) *
            ((∏ v, f _ (P v) (w v) * φ v ((M (D.componentAt v)).wt (w v))) *
              ∏ v, g _ (after w v) (Q v)) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [networkTerm, Finset.prod_congr rfl fun c _ => braiding_eq_sum (D.isPositive c) (hg _)
          (hgf _) (hg _) (hgf _) (w (c, true)) (after w (c, true)) (w (c, false))
          (after w (c, false)), Fintype.prod_sum, Finset.sum_mul]
        rw [← crossingLabels.sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
        simp only [crossingLabels, Equiv.coe_fn_mk, Finset.prod_mul_distrib, φ]
        simp only [Fintype.prod_prod_type (f := fun v : Fin D.numCrossings × Bool =>
            f _ (P v) (w v)),
          Fintype.prod_prod_type (f := fun v : Fin D.numCrossings × Bool => g _ (after w v) (Q v)),
          Fintype.prod_bool, Finset.prod_mul_distrib]
        ring
    _ = ∑ P : ∀ v, κ (D.componentAt v), ∑ Q : ∀ v, κ (D.componentAt v),
          (∏ c, WeightModule.braiding A (D.isPositive c) (N (D.componentAt (c, true)))
              (N (D.componentAt (c, false))) (P (c, true)) (P (c, false)) (after Q (c, true))
              (after Q (c, false))) *
            ∏ v, ∑ x, f _ (P v) x * φ v ((M (D.componentAt v)).wt x) * g _ x (Q v) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun P _ => ?_
        rw [Finset.sum_comm, ← (after_bijective (X := κ)).sum_comp]
        refine Finset.sum_congr rfl fun Q _ => ?_
        rw [Fintype.prod_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [prod_after (fun i => g i) w Q, ← Finset.prod_mul_distrib]
    _ = ∑ P : ∀ v, κ (D.componentAt v), networkTerm D A s N P := by
        have hx : ∀ v (p q : κ (D.componentAt v)),
            ∑ x, f _ p x * φ v ((M (D.componentAt v)).wt x) * g _ x q =
              φ v ((N (D.componentAt v)).wt q) * if p = q then 1 else 0 := by
          intro v p q
          rw [← Matrix.one_apply, ← hfg, Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : g _ x q = 0
          · simp [hx]
          · rw [(hg _).1 x q hx]
            ring
        refine Finset.sum_congr rfl fun P _ => ?_
        simp only [hx]
        rw [Finset.sum_eq_single P]
        · simp [networkTerm, φ]
        · intro Q _ hQ
          obtain ⟨v, hv⟩ := Function.ne_iff.1 hQ.symm
          rw [Finset.prod_eq_zero (Finset.mem_univ v) (by rw [if_neg hv, mul_zero]), mul_zero]
        · simp

/-- The state sum is additive in every component. -/
theorem network_sum {S : D.Component → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    {μ : ∀ i, S i → Type*} [∀ i t, Fintype (μ i t)] [∀ i t, DecidableEq (μ i t)]
    (M : ∀ i t, WeightModule K (μ i t)) :
    network D A s (fun i => WeightModule.sum (M i)) =
      ∑ σ : ∀ i, S i, network D A s fun i => M i (σ i) := by
  let e : (∀ v, Σ t, μ (D.componentAt v) t) ≃
      Σ a : ∀ v, S (D.componentAt v), ∀ v, μ (D.componentAt v) (a v) :=
    { toFun := fun w => ⟨fun v => (w v).1, fun v => (w v).2⟩
      invFun := fun x v => ⟨x.1 v, x.2 v⟩ }
  let σl : Type _ := ∀ x : {S' // S' ∈ Finset.univ.image D.componentSlots}, S (Sum.inl x)
  have hzero : ∀ a : ∀ v, S (D.componentAt v), after a ≠ a → ∀ y : ∀ v, μ _ (a v),
      networkTerm D A s (fun i => WeightModule.sum (M i)) (e.symm ⟨a, y⟩) = 0 := by
    intro a ha y
    obtain ⟨⟨c, b⟩, hc⟩ := Function.ne_iff.1 ha
    have hfst : ∀ v, (after (X := fun i => Σ t, μ i t) (e.symm ⟨a, y⟩) v).1 = after a v :=
      fun v => (congrFun (after_map (X := fun i => Σ t, μ i t) (Y := S) (fun _ x => x.1) _) v).symm
    refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ c) ?_) _
    generalize hT : after (X := fun i => Σ t, μ i t) (e.symm ⟨a, y⟩) (c, true) = T
    generalize hF : after (X := fun i => Σ t, μ i t) (e.symm ⟨a, y⟩) (c, false) = F
    obtain ⟨t, t'⟩ := T
    obtain ⟨u, u'⟩ := F
    refine (WeightModule.braiding_sum A _ _ _ _ _ _ _ _ _ _ _).trans (dif_neg fun hh => hc ?_)
    cases b
    · rw [← hfst, hF]; exact hh.2
    · rw [← hfst, hT]; exact hh.1
  have hterm : ∀ (σ : ∀ i, S i) (y : ∀ v, μ _ (σ (D.componentAt v))),
      networkTerm D A s (fun i => WeightModule.sum (M i)) (fun v => ⟨σ _, y v⟩) =
        networkTerm D A s (fun i => M i (σ i)) y := by
    intro σ y
    have h := after_map (X := fun i => μ i (σ i)) (Y := fun i => Σ t, μ i t)
      (fun i x => ⟨σ i, x⟩) y
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun c _ => ?_) rfl
    rw [show after (X := fun i => Σ t, μ i t) (fun v => ⟨σ _, y v⟩) = _ from h]
    exact (WeightModule.braiding_sum A _ _ _ _ _ _ _ _ _ _ _).trans (dif_pos ⟨rfl, rfl⟩)
  let cl : ∀ v : Fin D.numCrossings × Bool, {S' // S' ∈ Finset.univ.image D.componentSlots} :=
    fun v => ⟨D.componentSlots (v.1, D.inSlot v.1 v.2),
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let hat : σl → ∀ v, S (D.componentAt v) := fun τ v => τ (cl v)
  have hinj : Function.Injective hat := fun τ τ' h => funext fun x => by
    obtain ⟨v, hv⟩ := D.exists_componentAt_eq x
    obtain rfl : cl v = x := Sum.inl_injective hv
    exact congrFun h v
  have hrange : ∀ a : ∀ v, S (D.componentAt v), after a = a → a ∈ Set.range hat := by
    intro a ha
    have key : ∀ v, (⟨_, a (D.nextVisit v)⟩ : Σ i, S i) = ⟨_, a v⟩ := fun v => by
      conv_rhs => rw [← congrFun ha v]
      exact Sigma.ext (D.componentAt_nextVisit v) (eqRec_heq _ _).symm
    choose r hr using D.exists_componentAt_eq
    refine ⟨fun x => hr x ▸ a (r x), funext fun v => ?_⟩
    have hh := eq_of_componentAt_eq (f := fun v => (⟨_, a v⟩ : Σ i, S i)) key
      (show D.componentAt (r (cl v)) = D.componentAt v from hr (cl v))
    exact eq_of_heq ((eqRec_heq _ _).trans (Sigma.mk.inj hh).2)
  have hsum : ∑ w, networkTerm D A s (fun i => WeightModule.sum (M i)) w =
      ∑ τ : σl, ∑ y, networkTerm D A s (fun i => WeightModule.sum (M i))
        (e.symm ⟨hat τ, y⟩) := by
    rw [← e.symm.sum_comp, Fintype.sum_sigma]
    refine (Fintype.sum_of_injective hat hinj _ _ (fun a ha => ?_) fun τ => rfl).symm
    exact Finset.sum_eq_zero fun y _ => hzero a (fun h => ha (hrange a h)) y
  have htrace : ∀ k, (WeightModule.sum (M (Sum.inr k))).circleTrace A =
      ∑ t, (M (Sum.inr k) t).circleTrace A := fun k => by
    rw [WeightModule.circleTrace, Fintype.sum_sigma]
    rfl
  rw [network, hsum, Finset.prod_congr rfl fun k _ => htrace k, Fintype.prod_sum,
    Finset.sum_mul_sum, ← Fintype.sum_prod_type', ← (Equiv.sumPiEquivProdPi _).sum_comp]
  refine Finset.sum_congr rfl fun σ _ => congrArg₂ (· * ·) ?_ rfl
  exact Finset.sum_congr rfl fun y _ => hterm σ y

/-- The trace of a closed strand of `m` parallels is the value of `m` circles. -/
theorem circleTrace_tensorPower (A : Kˣ) : ∀ m : ℕ,
    (WeightModule.tensorPower A m).circleTrace A = (-(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) ^ m
  | 0 => by simp [WeightModule.circleTrace, WeightModule.tensorPower]
  | m + 1 => by
    rw [WeightModule.circleTrace, ← (WeightModule.consWord m).sum_comp, Fintype.sum_prod_type,
      pow_succ' (-(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) m, ← circleTrace_tensorPower A m,
      WeightModule.circleTrace, Finset.mul_sum,
      Fintype.sum_bool, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [WeightModule.tensorPower, WeightModule.reindex, Function.comp_apply,
      Equiv.symm_apply_apply, WeightModule.tensor, WeightModule.fundamental, if_true,
      Bool.false_eq_true, if_false, zpow_add, zpow_one, zpow_neg, Units.val_mul, ← add_mul]
    rw [inv_neg, ← inv_pow, Units.val_neg, Units.val_neg, Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val, ← sub_eq_add_neg]

theorem lettersAfter_eq_after {j : D.Component → ℕ} (w : Letters D j)
    (v : Fin D.numCrossings × Bool) :
    lettersAfter w v = after (X := fun i => Fin (j i) → Bool) w v := by
  have h : ∀ {i i' : D.Component} (e : i = i') (x : Fin (j i) → Bool),
      x ∘ Fin.cast (congrArg j e).symm = e ▸ x := by
    rintro i _ rfl x
    rfl
  exact h (D.componentAt_nextVisit v) (w (D.nextVisit v))

/-- On tensor powers of the fundamental module the state sum is that of the cable. -/
theorem network_tensorPower (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1) (j : D.Component → ℕ) :
    network D A s (fun i => WeightModule.tensorPower A (j i)) =
      cableStateSum A D s j *
        ∏ k, (-(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) ^ j (Sum.inr k) := by
  simp only [network, circleTrace_tensorPower]
  refine congrArg (· * _) (Finset.sum_congr rfl fun w _ => ?_)
  simp only [networkTerm, WeightModule.braiding_tensorPower hA, WeightModule.wt_tensorPower,
    LinkDiagram.strandCopies]
  exact congrArg (· * _) (Finset.prod_congr rfl fun c _ =>
    (congrArg₂ (gridWeight A _ _ _) (lettersAfter_eq_after w _) (lettersAfter_eq_after w _)).symm)

/-- A component of colour zero makes the state sum vanish. -/
theorem network_irreducible_of_eq_zero {n : D.Component → ℕ} {i : D.Component} (hi : n i = 0) :
    network D A s (fun i => WeightModule.irreducible A (n i)) = 0 := by
  rcases i with x | k
  · obtain ⟨v, hv⟩ := D.exists_componentAt_eq x
    have : IsEmpty (∀ v, Fin (n (D.componentAt v))) :=
      ⟨fun w => (Fin.cast (by rw [hv, hi]) (w v)).elim0⟩
    rw [network, Finset.univ_eq_empty, Finset.sum_empty, zero_mul]
  · have : IsEmpty (Fin (n (Sum.inr k))) := ⟨fun j => (Fin.cast hi j).elim0⟩
    rw [network, Finset.prod_eq_zero (Finset.mem_univ k), mul_zero]
    simp [WeightModule.circleTrace]

open Polynomial in
/-- The state sum on irreducible modules is the Chebyshev combination of those of the cables. -/
theorem network_irreducible (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1) (n : D.Component → ℕ) :
    network D A s (fun i => WeightModule.irreducible A (n i)) =
      ∑ j ∈ Fintype.piFinset (fun i => (Chebyshev.S ℤ ((n i : ℤ) - 1)).support),
        ((∏ i, (Chebyshev.S ℤ ((n i : ℤ) - 1)).coeff (j i) : ℤ) : K) *
          (cableStateSum A D s j *
            ∏ k, (-(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) ^ j (Sum.inr k)) := by
  let T : (D.Component → ℕ) → K := fun j =>
    cableStateSum A D s j * ∏ k, (-(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) ^ j (Sum.inr k)
  let L : (D.Component → ℤ[X]) → K := fun P =>
    ∑ j ∈ Fintype.piFinset (fun i => (P i).support), ((∏ i, (P i).coeff (j i) : ℤ) : K) * T j
  have hL : ∀ (P : D.Component → ℤ[X]) (B : D.Component → Finset ℕ), (∀ i, (P i).support ⊆ B i) →
      L P = ∑ j ∈ Fintype.piFinset B, ((∏ i, (P i).coeff (j i) : ℤ) : K) * T j := fun P B h =>
    Finset.sum_subset (Fintype.piFinset_subset _ _ h) fun j _ hj => by
      obtain ⟨i, hi⟩ := not_forall.1 (fun hh => hj (Fintype.mem_piFinset.2 hh))
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (notMem_support_iff.1 hi), Int.cast_zero,
        zero_mul]
  suffices hG : ∀ N, ∀ n : D.Component → ℕ, ∑ i, n i = N →
      network D A s (fun i => WeightModule.irreducible A (n i)) =
        L fun i => Chebyshev.S ℤ ((n i : ℤ) - 1) from hG _ n rfl
  intro N
  induction N using Nat.strong_induction_on with | _ N ih => ?_
  intro n hn
  by_cases hzero : ∃ i, n i = 0
  · obtain ⟨i, hi⟩ := hzero
    rw [network_irreducible_of_eq_zero hi]
    refine (Finset.sum_eq_zero fun j hj => ?_).symm
    have := Fintype.mem_piFinset.1 hj i
    simp [hi] at this
  push Not at hzero
  choose S hS hS' d hiso htop hX using fun i =>
    WeightModule.exists_isomorphic_tensorPower (A := A) hA (n i - 1)
  choose s₀ hs₀ hlt using htop
  have h1 : T (fun i => n i - 1) =
      ∑ σ : ∀ i, S i, network D A s fun i => WeightModule.irreducible A (d i (σ i)) := by
    rw [← network_sum fun i t => WeightModule.irreducible A (d i t),
      ← network_eq_of_isomorphic (M := fun i => WeightModule.tensorPower A (n i - 1)) hiso,
      network_tensorPower hA]
  have h2 : T (fun i => n i - 1) =
      ∑ σ : ∀ i, S i, L fun i => Chebyshev.S ℤ ((d i (σ i) : ℤ) - 1) := by
    let B : D.Component → Finset ℕ := fun i =>
      (Finset.univ.biUnion fun t => (Chebyshev.S ℤ ((d i t : ℤ) - 1)).support) ∪ {n i - 1}
    simp only [fun σ : ∀ i, S i => hL (fun i => Chebyshev.S ℤ ((d i (σ i) : ℤ) - 1)) B fun i =>
      (Finset.subset_biUnion_of_mem (fun t => (Chebyshev.S ℤ ((d i t : ℤ) - 1)).support)
        (Finset.mem_univ (σ i))).trans Finset.subset_union_left]
    have hprod : ∀ j : D.Component → ℕ,
        ∑ σ : ∀ i, S i,
          ((∏ i, (Chebyshev.S ℤ ((d i (σ i) : ℤ) - 1)).coeff (j i) : ℤ) : K) =
        ∏ i, (((X ^ (n i - 1) : ℤ[X]).coeff (j i) : ℤ) : K) := fun j => by
      simp only [hX, finsetSum_coeff, Int.cast_sum, Int.cast_prod]
      exact (Fintype.prod_sum fun i t =>
        (((Chebyshev.S ℤ ((d i t : ℤ) - 1)).coeff (j i) : ℤ) : K)).symm
    rw [Finset.sum_comm, Finset.sum_eq_single fun i => n i - 1]
    · rw [← Finset.sum_mul, hprod]
      simp
    · intro j _ hj
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hj
      rw [← Finset.sum_mul, hprod, Finset.prod_eq_zero (Finset.mem_univ i), zero_mul]
      simp [coeff_X_pow, hi]
    · intro h
      exact absurd (Fintype.mem_piFinset.2 fun i => Finset.mem_union_right _
        (Finset.mem_singleton_self _)) h
  have h3 : ∀ σ : ∀ i, S i, σ ≠ s₀ →
      network D A s (fun i => WeightModule.irreducible A (d i (σ i))) =
        L fun i => Chebyshev.S ℤ ((d i (σ i) : ℤ) - 1) := fun σ hσ => by
    refine ih _ ?_ _ rfl
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hσ
    rw [← hn]
    refine Finset.sum_lt_sum (fun k _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · by_cases hk : σ k = s₀ k
      · rw [hk, hs₀]; have := hzero k; omega
      · have := hlt k _ hk; have := hzero k; omega
    · have := hlt i _ hi; have := hzero i; omega
  have h4 := h1.symm.trans h2
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ s₀),
    Finset.sum_congr rfl fun σ hσ => h3 σ (Finset.ne_of_mem_erase hσ)] at h4
  have hd : ∀ i, d i (s₀ i) = n i := fun i => by rw [hs₀]; have := hzero i; omega
  have key : ∀ m : D.Component → ℕ, m = n →
      network D A s (fun i => WeightModule.irreducible A (m i)) =
        L (fun i => Chebyshev.S ℤ ((m i : ℤ) - 1)) →
      network D A s (fun i => WeightModule.irreducible A (n i)) =
        L fun i => Chebyshev.S ℤ ((n i : ℤ) - 1) := by
    rintro m rfl h
    exact h
  exact key _ (funext hd) (add_right_cancel h4)

/-- With one module on all components the state sum is the sum over labellings of the edges. -/
theorem network_const {γ : Type*} [Fintype γ] [DecidableEq γ] (M : WeightModule K γ) :
    network D A s (fun _ => M) =
      D.stateWeightSum (fun pos => WeightModule.braiding A pos M M)
          (fun v a => (((-A ^ 2) ^ (s v * M.wt a) : Kˣ) : K)) *
        M.circleTrace A ^ D.numFreeCircles := by
  have h : ∀ (w : Fin D.numCrossings × Bool → γ) v,
      after (X := fun _ => γ) w v = w (D.nextVisit v) := fun w v => by
    unfold after
    generalize D.componentAt_nextVisit v = e
    generalize D.componentAt v = i at e
    subst e
    rfl
  simp only [network, networkTerm, LinkDiagram.stateWeightSum, LinkDiagram.stateWeight, h,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end Canon.QHolonomicity
