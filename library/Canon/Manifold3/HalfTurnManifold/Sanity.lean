/-
Tests of the half-turn manifold.
-/
import Canon.Lemmas.Topology.CircleDegree
import Canon.Manifold3.HalfTurnManifold

/-!
# Tests of the half-turn manifold

Of any two maps from the manifold to the circle a non-trivial combination lifts to the line, so
the 3-torus is not one; it is compact, connected and doubly covered by the 3-torus.
-/

namespace Manifold3.HalfTurnTests

open Real Topology

noncomputable section

/-- The mapping torus of `-id` itself. -/
theorem mappingTorus :
    IsHalfTurnManifold (Homeomorph.MappingTorus (Homeomorph.inv (Circle × Circle))) :=
  ⟨Homeomorph.refl _⟩

/-- The notion is a topological invariant. -/
theorem of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (h : IsHalfTurnManifold X) : IsHalfTurnManifold Y :=
  h.map fun h => e.symm.trans h

/-- The two ends are glued by the inversion of both coordinates. -/
theorem glue (z w : Circle) :
    (Quot.mk _ ((z, w), 0) : Homeomorph.MappingTorus (Homeomorph.inv (Circle × Circle))) =
      Quot.mk _ ((z⁻¹, w⁻¹), 1) :=
  Quot.sound ⟨rfl, rfl, rfl⟩

/-- A map to the circle pulls back to `ℝ² × I` with a lift that has the periods of the torus and
a jump `2 π m` between the ends. -/
theorem exists_periodic_lift
    (g : C(Homeomorph.MappingTorus (Homeomorph.inv (Circle × Circle)), Circle)) :
    ∃ (φ : C((ℝ × ℝ) × unitInterval, ℝ)) (m : ℤ),
      (∀ x, Circle.exp (φ x) = g (Quot.mk _ ((Circle.exp x.1.1, Circle.exp x.1.2), x.2))) ∧
      (∀ a b t, φ ((a + 2 * π, b), t) = φ ((a, b), t)) ∧
      (∀ a b t, φ ((a, b + 2 * π), t) = φ ((a, b), t)) ∧
      ∀ a b, φ ((-a, -b), 1) = φ ((a, b), 0) + m * (2 * π) := by
  let f : C((ℝ × ℝ) × ℝ, Circle) :=
    ⟨fun x => g (Quot.mk _ ((Circle.exp x.1.1, Circle.exp x.1.2),
      Set.projIcc 0 1 zero_le_one x.2)), by
      exact g.continuous.comp (continuous_quot_mk.comp (by fun_prop))⟩
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (f 0)
  obtain ⟨Φ, ⟨-, hΦ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f
    (0 : (ℝ × ℝ) × ℝ) e₀ he₀
  let φ : C((ℝ × ℝ) × unitInterval, ℝ) := ⟨fun x => Φ (x.1, (x.2 : ℝ)), by fun_prop⟩
  have hφ : ∀ x, Circle.exp (φ x) =
      g (Quot.mk _ ((Circle.exp x.1.1, Circle.exp x.1.2), x.2)) := fun x => by
    refine (congrFun hΦ _).trans ?_
    show g (Quot.mk _ (_, Set.projIcc 0 1 zero_le_one ((x.2 : unitInterval) : ℝ))) = _
    rw [Set.projIcc_val]
  have hI : PreconnectedSpace ((ℝ × ℝ) × unitInterval) := inferInstance
  obtain ⟨p, hp⟩ := Circle.exists_int_of_exp_eq (F := fun x => φ ((x.1.1 + 2 * π, x.1.2), x.2))
    (G := φ) (by fun_prop) φ.continuous fun x => by
      rw [hφ, hφ, Circle.exp_add, Circle.exp_two_pi, mul_one]
  obtain ⟨q, hq⟩ := Circle.exists_int_of_exp_eq (F := fun x => φ ((x.1.1, x.1.2 + 2 * π), x.2))
    (G := φ) (by fun_prop) φ.continuous fun x => by
      rw [hφ, hφ, Circle.exp_add, Circle.exp_two_pi, mul_one]
  obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq (F := fun x : ℝ × ℝ => φ ((-x.1, -x.2), 1))
    (G := fun x => φ (x, 0)) (by fun_prop) (by fun_prop) fun x => by
      rw [hφ, hφ, glue, Circle.exp_neg, Circle.exp_neg]
  have hp0 : (p : ℝ) * (2 * π) = 0 := by
    have h1 := hp ((-(2 * π), 0), 1)
    have h2 := hm (2 * π, 0)
    have h3 := hp ((0, 0), 0)
    have h4 := hm (0, 0)
    simp at h1 h2 h3 h4
    linarith
  have hq0 : (q : ℝ) * (2 * π) = 0 := by
    have h1 := hq ((0, -(2 * π)), 1)
    have h2 := hm (0, 2 * π)
    have h3 := hq ((0, 0), 0)
    have h4 := hm (0, 0)
    simp at h1 h2 h3 h4
    linarith
  exact ⟨φ, m, hφ, fun a b t => by simpa [hp0] using hp ((a, b), t),
    fun a b t => by simpa [hq0] using hq ((a, b), t), fun a b => hm (a, b)⟩

/-- Of two maps to the circle, a non-trivial combination lifts to the line: the first Betti
number is at most one. -/
theorem exists_combination_lifts
    (g h : C(Homeomorph.MappingTorus (Homeomorph.inv (Circle × Circle)), Circle)) :
    ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧
      ∃ ψ : C(Homeomorph.MappingTorus (Homeomorph.inv (Circle × Circle)), ℝ),
        ∀ x, g x ^ a * h x ^ b = Circle.exp (ψ x) := by
  obtain ⟨φ, m, hφ, p₁, q₁, j₁⟩ := exists_periodic_lift g
  obtain ⟨χ, n, hχ, p₂, q₂, j₂⟩ := exists_periodic_lift h
  obtain ⟨a, b, hab, hzero⟩ : ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ a * m + b * n = 0 := by
    rcases eq_or_ne n 0 with rfl | hn
    · rcases eq_or_ne m 0 with rfl | hm
      · exact ⟨1, 0, Or.inl one_ne_zero, by simp⟩
      · exact ⟨0, 1, Or.inr one_ne_zero, by simp⟩
    · exact ⟨n, -m, Or.inl hn, by ring⟩
  let F : C((ℝ × ℝ) × unitInterval, ℝ) := ⟨fun x => a * φ x + b * χ x, by fun_prop⟩
  have per : ∀ (k l : ℤ) (u v : ℝ) (t : unitInterval),
      F ((u + k * (2 * π), v + l * (2 * π)), t) = F ((u, v), t) := by
    intro k l
    induction k using Int.induction_on with
    | zero =>
      induction l using Int.induction_on with
      | zero => intro u v t; simp
      | succ i ih =>
        intro u v t
        rw [← ih u v t]
        simp only [F, ContinuousMap.coe_mk]
        push_cast
        rw [show v + ((i : ℝ) + 1) * (2 * π) = v + (i : ℝ) * (2 * π) + 2 * π by ring, q₁, q₂]
      | pred i ih =>
        intro u v t
        rw [← ih u v t]
        simp only [F, ContinuousMap.coe_mk]
        push_cast
        rw [show v + -(i : ℝ) * (2 * π) = v + (-(i : ℝ) - 1) * (2 * π) + 2 * π by ring, q₁, q₂]
    | succ i ih =>
      intro u v t
      rw [← ih u v t]
      simp only [F, ContinuousMap.coe_mk]
      push_cast
      rw [show u + ((i : ℝ) + 1) * (2 * π) = u + (i : ℝ) * (2 * π) + 2 * π by ring, p₁, p₂]
    | pred i ih =>
      intro u v t
      rw [← ih u v t]
      simp only [F, ContinuousMap.coe_mk]
      push_cast
      rw [show u + -(i : ℝ) * (2 * π) = u + (-(i : ℝ) - 1) * (2 * π) + 2 * π by ring, p₁, p₂]
  let E : C((ℝ × ℝ) × unitInterval, (Circle × Circle) × unitInterval) :=
    ⟨fun x => ((Circle.exp x.1.1, Circle.exp x.1.2), x.2), by fun_prop⟩
  have hexp : IsOpenQuotientMap (Circle.exp : ℝ → Circle) :=
    ⟨Circle.exp_surjective, Circle.exp.continuous,
      Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap⟩
  have hE : IsQuotientMap E := ((hexp.prodMap hexp).prodMap IsOpenQuotientMap.id).isQuotientMap
  have hfac : Function.FactorsThrough F E := by
    rintro ⟨⟨u, v⟩, t⟩ ⟨⟨u', v'⟩, t'⟩ he
    simp only [E, ContinuousMap.coe_mk, Prod.mk.injEq] at he
    obtain ⟨⟨hu, hv⟩, rfl⟩ := he
    obtain ⟨k, rfl⟩ := Circle.exp_eq_exp.1 hu
    obtain ⟨l, rfl⟩ := Circle.exp_eq_exp.1 hv
    exact per k l u' v' t
  have hG : ∀ u v t, (hE.lift F hfac) ((Circle.exp u, Circle.exp v), t) = F ((u, v), t) :=
    fun u v t => congrArg (fun k : C((ℝ × ℝ) × unitInterval, ℝ) => k ((u, v), t))
      (hE.lift_comp F hfac)
  refine ⟨a, b, hab, ⟨Quot.lift (hE.lift F hfac) ?_,
    continuous_quot_lift _ (hE.lift F hfac).continuous⟩, ?_⟩
  · rintro ⟨⟨z, w⟩, t⟩ ⟨x, t'⟩ ⟨ht, ht', hx⟩
    simp only at ht ht' hx
    subst ht ht' hx
    obtain ⟨u, rfl⟩ := Circle.exp_surjective z
    obtain ⟨v, rfl⟩ := Circle.exp_surjective w
    show _ = (hE.lift F hfac) (((Circle.exp u)⁻¹, (Circle.exp v)⁻¹), 1)
    rw [← Circle.exp_neg, ← Circle.exp_neg, hG, hG]
    simp only [F, ContinuousMap.coe_mk, j₁, j₂]
    have : (a : ℝ) * m + b * n = 0 := by exact_mod_cast hzero
    linear_combination -(2 * π) * this
  · rintro ⟨⟨z, w⟩, t⟩
    obtain ⟨u, rfl⟩ := Circle.exp_surjective z
    obtain ⟨v, rfl⟩ := Circle.exp_surjective w
    show _ = Circle.exp ((hE.lift F hfac) _)
    rw [hG, ← hφ ((u, v), t), ← hχ ((u, v), t)]
    simp only [F, ContinuousMap.coe_mk, Circle.exp_add, ← zsmul_eq_mul, Circle.exp_zsmul]

/-- The first Betti number of a half-turn manifold is at most one: of two maps to the circle a
non-trivial combination lifts to the line. -/
theorem betti_le_one {X : Type*} [TopologicalSpace X] (h : IsHalfTurnManifold X)
    (g k : C(X, Circle)) :
    ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ ∃ ψ : C(X, ℝ), ∀ x, g x ^ a * k x ^ b = Circle.exp (ψ x) := by
  obtain ⟨e⟩ := h
  let E : C(Homeomorph.MappingTorus (Homeomorph.inv (Circle × Circle)), X) :=
    ⟨e.symm, e.symm.continuous⟩
  obtain ⟨a, b, hab, ψ, hψ⟩ := exists_combination_lifts (g.comp E) (k.comp E)
  exact ⟨a, b, hab, ψ.comp ⟨e, e.continuous⟩, fun x => by simpa [E] using hψ (e x)⟩

/-- It is compact and connected. -/
theorem compact_connected {X : Type*} [TopologicalSpace X] (h : IsHalfTurnManifold X) :
    CompactSpace X ∧ ConnectedSpace X := by
  obtain ⟨e⟩ := h
  have hsurj : Function.Surjective fun x => e.symm (Quot.mk _ x) :=
    e.symm.surjective.comp Quot.mk_surjective
  have hcont : Continuous fun x => e.symm (Quot.mk _ x) :=
    e.symm.continuous.comp continuous_quot_mk
  exact ⟨hsurj.compactSpace hcont, hsurj.connectedSpace hcont⟩

/-- The 3-torus covers it twice, with deck transformation `(z, w, u) ↦ (z⁻¹, w⁻¹, -u)`: the
holonomy has order two. -/
theorem double_cover {X : Type*} [TopologicalSpace X] (h : IsHalfTurnManifold X) :
    ∃ q : Circle × Circle × Circle → X, IsQuotientMap q ∧
      ∀ a b, q a = q b ↔ b = a ∨ b = (a.1⁻¹, a.2.1⁻¹, a.2.2 * Circle.exp π) := by
  obtain ⟨e⟩ := h
  let ι : Circle × Circle × Circle → Circle × Circle × Circle :=
    fun a => (a.1⁻¹, a.2.1⁻¹, a.2.2 * Circle.exp π)
  have hπ : Circle.exp π * Circle.exp π = 1 := by
    rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
  have hι : ∀ a, ι (ι a) = a := fun a => by simp [ι, mul_assoc, hπ]
  let s : Setoid (Circle × Circle × Circle) :=
    ⟨fun a b => b = a ∨ b = ι a, fun a => Or.inl rfl,
      fun h => h.elim (fun h => Or.inl h.symm) fun h => Or.inr (by rw [h, hι]),
      fun h h' => by
        rcases h with rfl | rfl
        · exact h'
        · rcases h' with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl (hι _)⟩
  have hιc : Continuous ι := by fun_prop
  have hopen : IsOpenQuotientMap (Quotient.mk s) := by
    refine ⟨Quotient.mk_surjective, continuous_quotient_mk', fun U hU => ?_⟩
    rw [← isQuotientMap_quotient_mk'.isOpen_preimage]
    have : Quotient.mk s ⁻¹' (Quotient.mk s '' U) = U ∪ ι ⁻¹' U := by
      ext a
      constructor
      · rintro ⟨b, hb, hba⟩
        rcases Quotient.exact hba with rfl | rfl
        · exact Or.inl hb
        · exact Or.inr (show ι (ι b) ∈ U by rwa [hι])
      · rintro (ha | ha)
        · exact ⟨a, ha, rfl⟩
        · exact ⟨ι a, ha, Quotient.sound (Or.inr (hι a).symm)⟩
    exact this ▸ hU.union (hU.preimage hιc)
  have : T2Space (Quotient s) := by
    refine (t2Space_iff_of_isOpenQuotientMap hopen).2 ?_
    have : {x : (Circle × Circle × Circle) × (Circle × Circle × Circle) |
        Quotient.mk s x.1 = Quotient.mk s x.2} = {x | x.2 = x.1} ∪ {x | x.2 = ι x.1} :=
      Set.ext fun _ => Quotient.eq
    rw [this]
    exact (isClosed_eq continuous_snd continuous_fst).union
      (isClosed_eq continuous_snd (hιc.comp continuous_fst))
  let P : Homeomorph.MappingTorus (Homeomorph.inv (Circle × Circle)) → Quotient s :=
    Quot.lift (fun x => Quotient.mk s (x.1.1, x.1.2, Circle.exp (π * (x.2 : ℝ)))) (by
      rintro ⟨⟨z, w⟩, t⟩ ⟨x, t'⟩ ⟨ht, ht', hx⟩
      simp only at ht ht' hx
      subst ht ht' hx
      exact Quotient.sound (Or.inr (by simp [ι])))
  have hP : Continuous P := continuous_quot_lift _ (continuous_quotient_mk'.comp (by fun_prop))
  have hsurj : Function.Surjective P := by
    rintro ⟨z, w, u⟩
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective u
    subst hθ
    have hr : ∀ k : ℤ, Circle.exp (π * (2 * k)) = 1 := fun k => by
      rw [show π * (2 * k) = (k : ℝ) * (2 * π) by ring, Circle.exp_int_mul_two_pi]
    rcases Int.even_or_odd' ⌊θ / π⌋ with ⟨k, hk | hk⟩
    · refine ⟨Quot.mk _ ((z, w), ⟨Int.fract (θ / π), Int.fract_nonneg _,
        (Int.fract_lt_one _).le⟩), Quotient.sound (Or.inl ?_)⟩
      refine Prod.ext rfl (Prod.ext rfl ?_)
      simp only [Int.fract, hk]
      push_cast
      rw [mul_sub, mul_div_cancel₀ _ Real.pi_ne_zero, Circle.exp_sub, hr, div_one]
    · refine ⟨Quot.mk _ ((z⁻¹, w⁻¹), ⟨Int.fract (θ / π), Int.fract_nonneg _,
        (Int.fract_lt_one _).le⟩), Quotient.sound (Or.inr ?_)⟩
      refine Prod.ext (inv_inv z).symm (Prod.ext (inv_inv w).symm ?_)
      show Circle.exp θ = Circle.exp (π * Int.fract (θ / π)) * Circle.exp π
      simp only [Int.fract, hk]
      push_cast
      rw [mul_sub, mul_div_cancel₀ _ Real.pi_ne_zero, mul_add, mul_one, Circle.exp_sub,
        Circle.exp_add, hr, one_mul, div_mul_cancel]
  have hinj : Function.Injective P := by
    rintro ⟨⟨z, w⟩, t⟩ ⟨⟨z', w'⟩, t'⟩ he
    have hcase : ∀ a b : ℝ, Circle.exp a = Circle.exp b → ∃ m : ℤ, a = b + m * (2 * π) :=
      fun a b h => Circle.exp_eq_exp.1 h
    rcases Quotient.exact he with h | h <;> simp only [ι, Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl, h⟩ := h
    · obtain ⟨m, hm⟩ := hcase _ _ h
      have hm' : (t' : ℝ) = t + 2 * m :=
        mul_left_cancel₀ Real.pi_ne_zero (by linear_combination hm)
      have h1 : (2 * m : ℝ) < 2 := by linarith [t.2.1, t'.2.2]
      have h2 : -2 < (2 * m : ℝ) := by linarith [t.2.2, t'.2.1]
      have hm0 : m = 0 := by
        have h1' : 2 * m < 2 := by exact_mod_cast h1
        have h2' : -2 < 2 * m := by exact_mod_cast h2
        omega
      have : t' = t := Subtype.ext (by simpa [hm0] using hm')
      rw [this]
    · rw [← Circle.exp_add] at h
      obtain ⟨m, hm⟩ := hcase _ _ h
      have hm' : (t' : ℝ) = t + (2 * m + 1) :=
        mul_left_cancel₀ Real.pi_ne_zero (by linear_combination hm)
      have h1 : (2 * m + 1 : ℝ) ≤ 1 := by linarith [t.2.1, t'.2.2]
      have h2 : -1 ≤ (2 * m + 1 : ℝ) := by linarith [t.2.2, t'.2.1]
      have hm0 : m = 0 ∨ m = -1 := by
        have h1' : 2 * m + 1 ≤ 1 := by exact_mod_cast h1
        have h2' : -1 ≤ 2 * m + 1 := by exact_mod_cast h2
        omega
      rcases hm0 with rfl | rfl
      · have ht : t = 0 := Subtype.ext (show (t : ℝ) = 0 by
          push_cast at hm'; linarith [t.2.1, t'.2.2])
        have ht' : t' = 1 := Subtype.ext (show (t' : ℝ) = 1 by
          push_cast at hm'; linarith [t.2.1, t'.2.2])
        subst ht ht'
        exact glue z w
      · have ht : t = 1 := Subtype.ext (show (t : ℝ) = 1 by
          push_cast at hm'; linarith [t.2.2, t'.2.1])
        have ht' : t' = 0 := Subtype.ext (show (t' : ℝ) = 0 by
          push_cast at hm'; linarith [t.2.2, t'.2.1])
        subst ht ht'
        simpa using (glue z⁻¹ w⁻¹).symm
  let Φ : Homeomorph.MappingTorus (Homeomorph.inv (Circle × Circle)) ≃ₜ Quotient s :=
    hP.homeoOfEquivCompactToT2 (f := Equiv.ofBijective P ⟨hinj, hsurj⟩)
  refine ⟨fun a => e.symm (Φ.symm (Quotient.mk s a)),
    (e.symm.isQuotientMap.comp Φ.symm.isQuotientMap).comp isQuotientMap_quotient_mk',
    fun a b => ?_⟩
  exact (e.symm.injective.comp Φ.symm.injective).eq_iff.trans Quotient.eq

/-- The 3-torus is not the half-turn manifold. -/
theorem not_torus : ¬IsHalfTurnManifold (Circle × Circle × Circle) := by
  rintro ⟨e⟩
  let k : C(Homeomorph.MappingTorus (Homeomorph.inv (Circle × Circle)),
      Circle × Circle × Circle) := ⟨e.symm, e.symm.continuous⟩
  obtain ⟨a, b, hab, ψ, hψ⟩ := exists_combination_lifts (ContinuousMap.fst.comp k)
    ((ContinuousMap.fst.comp ContinuousMap.snd).comp k)
  have key : ∀ x : Circle × Circle × Circle,
      x.1 ^ a * x.2.1 ^ b = Circle.exp (ψ (e x)) := fun x => by
    rw [← hψ (e x)]
    simp [k]
  have hd : ∀ (c : ℤ) (χ : C(Circle, ℝ)), (∀ z : Circle, z ^ c = Circle.exp (χ z)) → c = 0 := by
    intro c χ hχ
    have hn : (⟨fun z : Circle => z ^ c, continuous_zpow c⟩ : C(Circle, Circle)).Nullhomotopic := by
      rw [show (⟨fun z : Circle => z ^ c, continuous_zpow c⟩ : C(Circle, Circle)) =
        Circle.exp.comp χ from ContinuousMap.ext hχ]
      have h0 : χ.Nullhomotopic := by simpa using (id_nullhomotopic ℝ).comp_left χ
      exact h0.comp_right _
    rw [← Circle.degree_zpow c]
    exact Circle.degree_eq_zero_iff_nullhomotopic.2 hn
  have ha : a = 0 := hd a ⟨fun z => ψ (e (z, 1, 1)), by fun_prop⟩ fun z => by
    simpa using key (z, 1, 1)
  have hb : b = 0 := hd b ⟨fun z => ψ (e (1, z, 1)), by fun_prop⟩ fun z => by
    simpa using key (1, z, 1)
  exact hab.elim (fun h => h ha) (fun h => h hb)

/-- A point is not the half-turn manifold. -/
theorem not_subsingleton (X : Type*) [TopologicalSpace X] [Subsingleton X] :
    ¬IsHalfTurnManifold X := by
  rintro ⟨e⟩
  let F : Homeomorph.MappingTorus (Homeomorph.inv (Circle × Circle)) → Prop :=
    Quot.lift (fun x => x.2 = (0 : unitInterval) ∨ x.2 = 1) (by
      rintro x y ⟨h1, h2, -⟩
      simp [h1, h2])
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have h : e (e.symm (Quot.mk _ ((1, 1), 0))) = e (e.symm (Quot.mk _ ((1, 1), half))) :=
    congrArg e (Subsingleton.elim _ _)
  rw [e.apply_symm_apply, e.apply_symm_apply] at h
  have h' : F (Quot.mk _ ((1, 1), half)) := h ▸ (Or.inl rfl : F (Quot.mk _ ((1, 1), 0)))
  rcases h' with h' | h' <;>
  · have := congrArg Subtype.val h'
    norm_num [half] at this

end

end Manifold3.HalfTurnTests
