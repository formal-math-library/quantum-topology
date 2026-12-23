/-
The peripheral group in the action on the tree of a lift of an ideal point.
-/
import Canon.Lemmas.CharacterVariety.PeriodicParabolic
import Canon.Lemmas.Manifold3.CyclicSurgery.Minimal.LiftAction

/-!
# The peripheral group at a lift of an ideal point

In the setting of `LiftAction`, a commutative group `Q` maps to `Γ` so that each of its elements is
conjugate to the image of the lattice and each element of the lattice to one of `Q`, one element
at a time; this is what the free homotopy classes of the curves of a boundary torus give.  The
preimage of `Q` is then commutative, with the same squared traces as the lattice.

## Main results

* `Manifold3.CyclicSurgery.exists_peripheralAction`: the discriminant of `r` divides those of the
  lattice, or the quotient acts with a vertex fixed by `Q`, and an element of the class of `r`
  fixes the star of every such vertex.
-/

open Matrix AlgebraicSet CharacterVariety

namespace Manifold3.CyclicSurgery

/-- In `SL₂` of a field of characteristic other than two, factors of square one do not change
squared traces of conjugates. -/
theorem trace_conj_mul_sq {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (A C Z : SpecialLinearGroup (Fin 2) K) (hZ : Z ^ 2 = 1) :
    (C * A * C⁻¹ * Z).1.trace ^ 2 = A.1.trace ^ 2 := by
  have hc : (C * A * C⁻¹).1.trace = A.1.trace := by
    rw [SpecialLinearGroup.coe_mul, trace_mul_comm, ← SpecialLinearGroup.coe_mul, ← mul_assoc,
      inv_mul_cancel, one_mul]
  rw [SpecialLinearGroup.coe_mul]
  rcases BruhatTitsB.coe_eq_one_or_eq_neg_one_of_sq_eq_one h2 Z hZ with e | e <;>
    simp [e, trace_neg, ← hc]

/-- Elements that commute up to a factor of square one commute, or the second has trace zero. -/
theorem commute_or_trace_eq_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (A B Z : SpecialLinearGroup (Fin 2) K) (hZ : Z ^ 2 = 1) (h : A * B = Z * (B * A)) :
    Commute A B ∨ B.1.trace = 0 := by
  rcases BruhatTitsB.coe_eq_one_or_eq_neg_one_of_sq_eq_one h2 Z hZ with e | e
  · exact Or.inl (by rw [show Z = 1 from Subtype.ext e, one_mul] at h; exact h)
  right
  have hab : A.1 * B.1 = -(B.1 * A.1) := by
    have := congrArg Subtype.val h
    simpa [e] using this
  have h1 : A.1 * B.1 * A⁻¹.1 = -B.1 := by
    rw [hab, neg_mul, mul_assoc, ← SpecialLinearGroup.coe_mul, mul_inv_cancel,
      SpecialLinearGroup.coe_one, mul_one]
  have htr : B.1.trace = -B.1.trace := by
    rw [← trace_neg, ← h1, trace_mul_comm, ← mul_assoc, ← SpecialLinearGroup.coe_mul,
      inv_mul_cancel, SpecialLinearGroup.coe_one, one_mul]
  have : 2 * B.1.trace = 0 := by linear_combination htr
  exact (mul_eq_zero.1 this).resolve_left h2

/-- The trace function vanishes where the trace at a lift does. -/
theorem curveTrace_eq_zero {G : Type*} [Group G] {C : Curve (characterCoordinateRing G)}
    {x : Place ℂ C.functionField} {D : Curve (coordinateRing G)} {y : Place ℂ D.functionField}
    (h : IsLift D y C x) {g : G} (hg : (curveTautologicalRep D g).1.trace = 0) :
    curveTrace C g = 0 := by
  obtain ⟨-, -, hcl, -⟩ := h
  set φ : C.functionField →+* D.functionField := functionFieldMap (n := 2) D C hcl with hφdef
  exact φ.injective (by rw [map_curveTrace D C hcl φ hφdef g, hg, map_zero])

/-- A two-generated group that acts through commuting matrices of integral trace fixes a
vertex. -/
theorem exists_fixed_of_commute_lift {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {Γ Q : Type*} [Group Γ] [Group Q] (act : Γ →* Equiv.Perm (BruhatTitsB.Vertex R K)) (j : Q →* Γ)
    (hgen : ∃ a b : Q, Subgroup.closure {a, b} = ⊤) (L : Q → SpecialLinearGroup (Fin 2) K)
    (hL : ∀ a u, act (j a) u = L a • u) (hcomm : ∀ a b, Commute (L a) (L b))
    (hint : ∀ a, (L a).1.trace ∈ Set.range (algebraMap R K)) :
    ∃ u, ∀ a, act (j a) u = u := by
  obtain ⟨a, b, hab⟩ := hgen
  obtain ⟨u, hu⟩ := exists_vertex_fixed_closure_pair (R := R)
    (MonoidHom.id (SpecialLinearGroup (Fin 2) K)) (hcomm a b) (hint a) (hint b)
  refine ⟨u, fun c => ?_⟩
  have hc : c ∈ Subgroup.closure ({a, b} : Set Q) := hab ▸ Subgroup.mem_top c
  induction hc using Subgroup.closure_induction with
  | mem c hc =>
    rw [hL]
    refine hu _ (Subgroup.subset_closure ?_)
    rcases hc with rfl | rfl
    exacts [Or.inl rfl, Or.inr rfl]
  | one => rw [map_one, map_one]; rfl
  | mul c d _ _ hc hd => rw [map_mul, map_mul, Equiv.Perm.mul_apply, hd, hc]
  | inv c _ hc => rw [map_inv, map_inv, Equiv.Perm.inv_eq_iff_eq, hc]

variable {G Γ Q : Type*} [Group G] [Group Γ] [Group Q] {C : Curve (characterCoordinateRing G)}
  {x : Place ℂ C.functionField} {D : Curve (coordinateRing G)} {y : Place ℂ D.functionField}

/-- Elements with conjugate images modulo a kernel of exponent two have equal squared traces at a
lift. -/
theorem curveTrace_sq_eq (h : IsLift D y C x) (π : G →* Γ) (hπ : Function.Surjective π)
    (hker : ∀ z ∈ π.ker, z ^ 2 = 1) {g g' : G} (hc : IsConj (π g) (π g')) :
    curveTrace C g' ^ 2 = curveTrace C g ^ 2 := by
  obtain ⟨c, hc⟩ := isConj_iff.1 hc
  obtain ⟨c, rfl⟩ := hπ c
  have hz : (c * g * c⁻¹)⁻¹ * g' ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul, map_inv, hc, inv_mul_cancel]
  have h2 : (2 : D.functionField) ≠ 0 := by
    have : CharZero D.functionField :=
      charZero_of_injective_algebraMap (algebraMap ℂ D.functionField).injective
    exact two_ne_zero
  have key := trace_conj_mul_sq h2 (curveTautologicalRep D g) (curveTautologicalRep D c)
    (curveTautologicalRep D ((c * g * c⁻¹)⁻¹ * g')) (by rw [← map_pow, hker _ hz, map_one])
  rw [← map_inv, ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel_left] at key
  obtain ⟨-, -, hcl, -⟩ := h
  set φ : C.functionField →+* D.functionField := functionFieldMap (n := 2) D C hcl with hφdef
  refine φ.injective ?_
  rw [map_pow, map_pow, map_curveTrace D C hcl φ hφdef g', map_curveTrace D C hcl φ hφdef g, key]

/-- The preimage of the image of `Q` has commutative image in the tautological representation:
otherwise some non-trivial element of the lattice has trace zero on the curve. -/
theorem commute_of_mem_comap (h : IsLift D y C x) (π : G →* Γ) (hπ : Function.Surjective π)
    (hker : ∀ z ∈ π.ker, z ^ 2 = 1) (ι : Multiplicative (ℤ × ℤ) →* G)
    (hne : ∀ v, v ≠ 1 → curveTrace C (ι v) ≠ 0) (j : Q →* Γ) (hQ : ∀ a b : Q, Commute a b)
    (hj : ∀ a, ∃ v, IsConj (j a) (π (ι v))) :
    ∀ a ∈ j.range.comap π, ∀ b ∈ j.range.comap π,
      Commute (curveTautologicalRep D a) (curveTautologicalRep D b) := by
  have hchar : CharZero D.functionField :=
    charZero_of_injective_algebraMap (algebraMap ℂ D.functionField).injective
  rintro a ⟨qa, ha⟩ b ⟨qb, hb⟩
  have hz : a * b * (b * a)⁻¹ ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul, ← ha, ← hb, ← map_mul, ← map_mul,
      (hQ qa qb).eq, mul_inv_cancel]
  refine (commute_or_trace_eq_zero two_ne_zero _ _ _
    (by rw [← map_pow, hker _ hz, map_one] :
      curveTautologicalRep D (a * b * (b * a)⁻¹) ^ 2 = 1)
    (by rw [← map_mul, ← map_mul, ← map_mul, inv_mul_cancel_right])).resolve_right fun htr => ?_
  obtain ⟨v, hv⟩ := hj qb
  rw [hb] at hv
  have hsq := curveTrace_sq_eq h π hπ hker hv
  rw [curveTrace_eq_zero h htr, zero_pow two_ne_zero] at hsq
  by_cases hv1 : v = 1
  · -- `b` is in the kernel, so its trace is plus or minus two
    rw [hv1, map_one, map_one, isConj_one_left] at hv
    have hb2 := trace_conj_mul_sq two_ne_zero 1 1 (curveTautologicalRep D b)
      (by rw [← map_pow, hker b (MonoidHom.mem_ker.2 hv), map_one])
    rw [one_mul, inv_one, one_mul, one_mul, htr, zero_pow two_ne_zero] at hb2
    norm_num [SpecialLinearGroup.coe_one, trace_one] at hb2
  · exact hne v hv1 (pow_eq_zero_iff two_ne_zero |>.1 hsq)

/-- An element conjugate to the lattice modulo the kernel has integral trace at the lift. -/
theorem trace_mem_of_isConj (h : IsLift D y C x) (π : G →* Γ) (hπ : Function.Surjective π)
    (hker : ∀ z ∈ π.ker, z ^ 2 = 1) (ι : Multiplicative (ℤ × ℤ) →* G)
    (hreg : ∀ v, curveTrace C (ι v) ∈ x.ring) {g : G} (hg : ∃ v, IsConj (π g) (π (ι v))) :
    (curveTautologicalRep D g).1.trace ∈ y.ring := by
  obtain ⟨v, hv⟩ := hg
  have hsq := curveTrace_sq_eq h π hπ hker hv
  refine (trace_mem_iff h _).2 ?_
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsq with e | e
  · exact e ▸ hreg v
  · exact (neg_neg (curveTrace C g)) ▸ e ▸ neg_mem (hreg v)

/-- If the discriminant of `r` does not divide those of the lattice, a lift of the class of `r` in
the preimage of `Q` fixes the star of every vertex fixed by the preimage. -/
theorem smul_eq_of_not_dvd (h : IsLift D y C x) (π : G →* Γ) (hπ : Function.Surjective π)
    (hker : ∀ z ∈ π.ker, z ^ 2 = 1) (ι : Multiplicative (ℤ × ℤ) →* G) (j : Q →* Γ)
    (hcomm : ∀ a ∈ j.range.comap π, ∀ b ∈ j.range.comap π,
      Commute (curveTautologicalRep D a) (curveTautologicalRep D b))
    (hj' : ∀ v, ∃ a, IsConj (j a) (π (ι v))) {r : Multiplicative (ℤ × ℤ)}
    (hdiv : ¬∀ v, ∃ q ∈ x.ring,
        q * (curveTrace C (ι r) ^ 2 - 4) = curveTrace C (ι v) ^ 2 - 4)
    {g : G} (hg : g ∈ j.range.comap π) (hgr : IsConj (π g) (π (ι r)))
    {u w : BruhatTitsB.Vertex y.ring D.functionField}
    (hu : ∀ b ∈ j.range.comap π, curveTautologicalRep D b • u = u)
    (hw : w = u ∨ (BruhatTitsB.tree y.ring D.functionField).Adj u w) :
    curveTautologicalRep D g • w = w := by
  refine (exists_mul_eq_or_forall_star_fixed h (j.range.comap π) hcomm hg).elim (fun hd => ?_)
    fun hs => hs u hu w hw
  refine absurd (fun v => ?_) hdiv
  obtain ⟨b, hb⟩ := hj' v
  obtain ⟨b', hb'⟩ := hπ (j b)
  rw [← hb'] at hb
  obtain ⟨q, hq, hqe⟩ := hd b' ⟨b, hb'.symm⟩
  exact ⟨q, hq, by rw [curveTrace_sq_eq h π hπ hker hgr, curveTrace_sq_eq h π hπ hker hb, hqe]⟩

/-- **The peripheral action.** Let every element of `Q` be conjugate to one of the lattice in `Γ`
and conversely, let no lattice element other than one have constant trace and let all of them be
regular at the point. Then the discriminant of `r` divides those of the lattice, or `Γ` acts on
the tree of the lift so that `Q` fixes a vertex and every element of the class of `r` fixes the
star of every vertex fixed by `Q`. -/
theorem exists_peripheralAction (h : IsLift D y C x) (π : G →* Γ) (hπ : Function.Surjective π)
    (hker : ∀ z ∈ π.ker, z ^ 2 = 1) (ι : Multiplicative (ℤ × ℤ) →* G)
    (hne : ∀ v, v ≠ 1 → curveTrace C (ι v) ≠ 0)
    (hreg : ∀ v, curveTrace C (ι v) ∈ x.ring) (j : Q →* Γ) (hQ : ∀ a b : Q, Commute a b)
    (hgen : ∃ a b : Q, Subgroup.closure {a, b} = ⊤)
    (hj : ∀ a, ∃ v, IsConj (j a) (π (ι v))) (hj' : ∀ v, ∃ a, IsConj (j a) (π (ι v)))
    (r : Multiplicative (ℤ × ℤ)) :
    (∀ v, ∃ q ∈ x.ring,
        q * (curveTrace C (ι r) ^ 2 - 4) = curveTrace C (ι v) ^ 2 - 4) ∨
      ∃ act : Γ →* Equiv.Perm (BruhatTitsB.Vertex y.ring D.functionField),
        (∀ g u, act (π g) u = curveTautologicalRep D g • u) ∧
        (∀ (γ : Γ) u w, (BruhatTitsB.tree y.ring D.functionField).Adj u w →
          (BruhatTitsB.tree y.ring D.functionField).Adj (act γ u) (act γ w)) ∧
        (∀ (γ : Γ) u, ¬(BruhatTitsB.tree y.ring D.functionField).Adj u (act γ u)) ∧
        (∀ u, ∃ γ, act γ u ≠ u) ∧ (∃ u, ∀ a, act (j a) u = u) ∧
        ∀ a, IsConj (j a) (π (ι r)) → ∀ u, (∀ b, act (j b) u = u) →
          ∀ w, w = u ∨ (BruhatTitsB.tree y.ring D.functionField).Adj u w → act (j a) w = w := by
  refine or_iff_not_imp_left.2 fun hdiv => ?_
  refine Exists.elim (exists_action_of_isLift h π hπ hker) fun act hprop => ?_
  refine ⟨act, hprop.1, hprop.2.1, hprop.2.2.1, hprop.2.2.2, ?_⟩
  have hcomm := commute_of_mem_comap h π hπ hker ι hne j hQ hj
  choose lift hlift using fun a : Q => hπ (j a)
  have hL : ∀ a u, act (j a) u = curveTautologicalRep D (lift a) • u := fun a u =>
    (congrArg (fun g => act g u) (hlift a).symm).trans (hprop.1 (lift a) u)
  have hmem : ∀ a, lift a ∈ j.range.comap π := fun a => ⟨a, (hlift a).symm⟩
  refine ⟨exists_fixed_of_commute_lift act j hgen (fun a => curveTautologicalRep D (lift a)) hL
    (fun a b => hcomm _ (hmem a) _ (hmem b))
    fun a => ⟨⟨_, trace_mem_of_isConj h π hπ hker ι hreg (hlift a ▸ hj a)⟩, rfl⟩,
    fun a ha u hu w hw => (hL a w).trans ?_⟩
  refine smul_eq_of_not_dvd h π hπ hker ι j hcomm hj' hdiv (hmem a) (hlift a ▸ ha)
    (fun g hg => ?_) hw
  obtain ⟨b, hb⟩ := hg
  exact (hprop.1 g u).symm.trans ((congrArg (fun g => act g u) hb.symm).trans (hu b))

end Manifold3.CyclicSurgery
