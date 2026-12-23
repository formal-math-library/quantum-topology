/-
A tower of cyclic coverings from a cocycle, and its maps to finite covers.
-/
import Canon.Lemmas.CassonGordon.Acyclicity.Lift
import Canon.Lemmas.CassonGordon.Twisted.ConvexModel
import Canon.Lemmas.Covering.FiniteCoveringManifold
import Canon.Lemmas.Covering.SimplyConnectedCover

/-!
# The tower of a cocycle over a cyclic covering

Let `E` be an infinite cyclic covering, `U` its quotient by the multiples of `n` and `a` a
cocycle of `U` with values in `ℤ/N`.  The cover of the pulled back cocycle is a covering `X` of `E`
with group `ℤ/N`, on which a lift of the `n`-th deck transformation generates an infinite cyclic
action with quotient the cover of `a` over `U`.  The tower maps onto the part over `U` of every
cover with group `ℤ/N × ℤ/L` in which `U` carries `a` and the degree.

## Main results

* `FarTopology.CG.exists_cyclicTower`: the tower.
* `FarTopology.CG.exists_towerMap`: the map to a finite cover.
-/

open Set Function Topology AlgebraicTopology SingularSimplex
open Knot.CassonGordon (IsCocycleCover exists_isCocycleCover)

noncomputable section

namespace FarTopology.CG

variable {E W U : Type} [TopologicalSpace E] [TopologicalSpace W] [TopologicalSpace U]
  [LocallyPathConnectedSpace E] [LocallyPathConnectedSpace U] [AddAction ℤ E] {r : E → W}
  {q₀ : C(E, U)} {n N : ℕ}

/-- **The tower of a cocycle over a cyclic covering.** -/
theorem exists_cyclicTower (hr : IsAddQuotientCoveringMap r ℤ) (hn : n ≠ 0) [NeZero N]
    (hq₀ : IsLocalHomeomorph q₀) (hq₀s : Surjective q₀)
    (hq₀f : ∀ e e', q₀ e = q₀ e' ↔ ∃ k : ℤ, ((n : ℤ) * k) +ᵥ e = e')
    {a : singularCochain U (ZMod N) 1} (ha : a ∈ singularCocyclesB ℤ U (ZMod N) 1)
    (hloc : ∀ u, ∃ V ∈ 𝓝 u, ∃ f : U → ZMod N, ∀ e : (TopCat.toSSet.obj (TopCat.of U)).obj
      (Opposite.op (SimplexCategory.mk 1)), (∀ s, toMap e s ∈ V) →
        a e = f (toMap e (stdSimplex.vertex 1)) - f (toMap e (stdSimplex.vertex 0))) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : AddAction ℤ X) (π : C(X, E)) (G₀ : X ≃ₜ X)
      (b : X → ZMod N) (Y' : Type) (_ : TopologicalSpace Y') (r' : C(X, Y')) (π' : C(Y', U)),
      IsCoveringMap π ∧ Surjective π ∧
      (∀ x, π (G₀ x) = π x) ∧ (∀ x y, π x = π y → ∃ i : ℕ, y = (G₀ ^ i) x) ∧ G₀ ^ N = 1 ∧
      (∀ x i, 0 < i → i < N → (G₀ ^ i) x ≠ x) ∧
      (∀ x, π ((1 : ℤ) +ᵥ x) = (n : ℤ) +ᵥ π x) ∧
      (∀ x, G₀ ((1 : ℤ) +ᵥ x) = (1 : ℤ) +ᵥ G₀ x) ∧
      IsCocycleCover (fun e => a (singularSimplexMap 1 q₀ e)) π b ∧
      (∀ x, b ((1 : ℤ) +ᵥ x) = b x) ∧ (∀ x, b (G₀ x) = 1 + b x) ∧
      IsAddQuotientCoveringMap r' ℤ ∧ IsCoveringMap π' ∧ IsClosedMap π' ∧
      (∀ u, (π' ⁻¹' {u}).Finite) ∧ ∀ x, π' (r' x) = q₀ (π x) := by
  -- the cover over `E`
  have hshift : ∀ k : ℤ, ∀ e, q₀ (((n : ℤ) * k) +ᵥ e) = q₀ e := fun k e =>
    ((hq₀f e _).2 ⟨k, rfl⟩).symm
  have haE : (fun e => a (singularSimplexMap 1 q₀ e)) ∈ singularCocyclesB ℤ E (ZMod N) 1 :=
    (singularCocycleMap ℤ (ZMod N) 1 q₀ ⟨a, ha⟩).2
  obtain ⟨X, tX, actA, π, b, hπq, hb, hbt⟩ := exists_isCocycleCover haE fun e => by
    obtain ⟨V, hV, f, hf⟩ := hloc (q₀ e)
    refine ⟨q₀ ⁻¹' V, q₀.continuous.continuousAt.preimage_mem_nhds hV, fun x => f (q₀ x),
      fun τ hτ => ?_⟩
    rw [hf _ fun s => by rw [toMap_singularSimplexMap]; exact hτ s]
    simp [toMap_singularSimplexMap]
  have hπ : IsCoveringMap π := hπq.isCoveringMap
  have : LocallyPathConnectedSpace X := hπ.isLocalHomeomorph.locallyPathConnectedSpace
  have hπc : ∀ (c : ZMod N) x, π (c +ᵥ x) = π x := fun c x =>
    hπq.apply_eq_iff_mem_orbit.2 ⟨c, rfl⟩
  -- the lifts of the multiples of the `n`-th deck transformation
  have hlift : ∀ k : ℤ, ∃ h : C(X, X), (∀ x, π (h x) = ((n : ℤ) * k) +ᵥ π x) ∧
      ∀ x, b (h x) = b x := fun k =>
    hb.exists_lift hπ.isLocalHomeomorph
      (⟨fun x => ((n : ℤ) * k) +ᵥ π x, (hr.continuous_const_vadd _).comp π.continuous⟩ : C(X, E))
      b fun τ => by
        rw [← hb.edge τ]
        congr 2
        refine ext_toMap fun s => ?_
        rw [toMap_singularSimplexMap, toMap_singularSimplexMap]
        exact hshift k _
  choose h hπh hbh using hlift
  let act : AddAction ℤ X :=
    { vadd := fun k x => h k x
      zero_vadd := fun x => hb.eq_of_eq ((hπh 0 x).trans (by rw [mul_zero, zero_vadd])) (hbh 0 x)
      add_vadd := fun k l x => hb.eq_of_eq
        (by
          show π (h (k + l) x) = π (h k (h l x))
          rw [hπh, hπh, hπh, ← add_vadd, mul_add])
        (by
          show b (h (k + l) x) = b (h k (h l x))
          rw [hbh, hbh, hbh]) }
  have hπv : ∀ (k : ℤ) x, π (k +ᵥ x) = ((n : ℤ) * k) +ᵥ π x := hπh
  have hbv : ∀ (k : ℤ) x, b (k +ᵥ x) = b x := hbh
  have hcv : ∀ k : ℤ, Continuous (k +ᵥ · : X → X) := fun k => (h k).continuous
  -- the generator
  let G₀ : X ≃ₜ X :=
    { toFun := fun x => (1 : ZMod N) +ᵥ x
      invFun := fun x => (-1 : ZMod N) +ᵥ x
      left_inv := fun x => neg_vadd_vadd _ x
      right_inv := fun x => vadd_neg_vadd _ x
      continuous_toFun := hπq.continuous_const_vadd 1
      continuous_invFun := hπq.continuous_const_vadd (-1) }
  have hGpow : ∀ (i : ℕ) x, (G₀ ^ i) x = (i : ZMod N) +ᵥ x := fun i => by
    induction i with
    | zero => exact fun x => ((congrArg (· +ᵥ x) Nat.cast_zero).trans (zero_vadd _ x)).symm
    | succ i ih =>
      intro x
      rw [pow_succ, Nat.cast_succ, add_vadd]
      exact ih _
  -- the cover over `U`
  obtain ⟨Y', tY, actY, π', b', hπ'q, hb', -⟩ := exists_isCocycleCover ha hloc
  have hπ' : IsCoveringMap π' := hπ'q.isCoveringMap
  obtain ⟨r', hπr, hbr⟩ := hb'.exists_lift hπ'.isLocalHomeomorph (q₀.comp π) b fun τ => by
    rw [Knot.CassonGordon.singularSimplexMap_comp]
    exact hb.edge τ
  have hr'l : IsLocalHomeomorph r' := by
    refine IsLocalHomeomorph.of_comp (g := π') ?_ hπ'.isLocalHomeomorph r'.continuous
    rw [show ⇑π' ∘ ⇑r' = ⇑q₀ ∘ ⇑π from funext hπr]
    exact hq₀.comp hπ.isLocalHomeomorph
  have hr's : Surjective r' := fun y => by
    obtain ⟨e, he⟩ := hq₀s (π' y)
    obtain ⟨x, hx, hbx⟩ := hb.exists_point e (b' y)
    exact ⟨x, hb'.eq_of_eq (by rw [hπr, ContinuousMap.comp_apply, hx, he]) (by rw [hbr, hbx])⟩
  have hr'f : ∀ x x', r' x = r' x' ↔ ∃ k : ℤ, k +ᵥ x' = x := fun x x' => by
    refine ⟨fun hxx => ?_, ?_⟩
    · have h1 := congrArg π' hxx
      rw [hπr, hπr, ContinuousMap.comp_apply, ContinuousMap.comp_apply] at h1
      obtain ⟨k, hk⟩ := (hq₀f _ _).1 h1.symm
      exact ⟨k, hb.eq_of_eq ((hπv k x').trans hk)
        ((hbv k x').trans (by rw [← hbr, ← hbr, hxx]))⟩
    · rintro ⟨k, rfl⟩
      exact hb'.eq_of_eq (by rw [hπr, hπr, ContinuousMap.comp_apply, ContinuousMap.comp_apply,
        hπv, hshift]) (by rw [hbr, hbr, hbv])
  have hr' : IsAddQuotientCoveringMap r' ℤ :=
    { toIsQuotientMap := hr'l.isOpenMap.isQuotientMap r'.continuous hr's
      continuous_const_vadd := hcv
      apply_eq_iff_mem_orbit := fun {e₁ e₂} => hr'f e₁ e₂
      disjoint := fun x => by
        obtain ⟨V, hV, hV'⟩ := hr.disjoint (π x)
        refine ⟨π ⁻¹' V, π.continuous.continuousAt.preimage_mem_nhds hV,
          fun k ⟨_, ⟨y, hy, rfl⟩, hy'⟩ => ?_⟩
        have h0 := hV' ((n : ℤ) * k) ⟨_, ⟨π y, hy, rfl⟩, by
          show ((n : ℤ) * k) +ᵥ π y ∈ V
          rw [← hπv]
          exact hy'⟩
        exact (mul_eq_zero.1 h0).resolve_left (by exact_mod_cast hn) }
  refine ⟨X, tX, act, π, G₀, b, Y', tY, r', π', hπ, fun e => ?_, fun x => hπc 1 x,
    fun x y hxy => ?_, ?_, fun x i hi hiN hx => ?_, fun x => ?_, fun x => ?_, hb, hbv 1,
    fun x => hbt 1 x, hr', hπ', hπ'q.toMultiplicative.isClosedMap_of_finite, fun u => ?_, hπr⟩
  · obtain ⟨x, hx, -⟩ := hb.exists_point e 0
    exact ⟨x, hx⟩
  · obtain ⟨c, rfl⟩ := hπq.apply_eq_iff_mem_orbit.1 hxy.symm
    exact ⟨c.val, by rw [hGpow, ZMod.natCast_zmod_val]⟩
  · exact Homeomorph.ext fun x => (hGpow N x).trans (by rw [ZMod.natCast_self, zero_vadd]; rfl)
  · have h0 := congrArg b hx
    rw [hGpow, hbt, add_eq_right, ZMod.natCast_eq_zero_iff] at h0
    exact absurd (Nat.le_of_dvd hi h0) (not_le.2 hiN)
  · rw [hπv, mul_one]
  · refine hb.eq_of_eq ?_ ?_
    · show π ((1 : ZMod N) +ᵥ ((1 : ℤ) +ᵥ x)) = π ((1 : ℤ) +ᵥ ((1 : ZMod N) +ᵥ x))
      rw [hπc, hπv, hπv, hπc]
    · show b ((1 : ZMod N) +ᵥ ((1 : ℤ) +ᵥ x)) = b ((1 : ℤ) +ᵥ ((1 : ZMod N) +ᵥ x))
      rw [hbt, hbv, hbv, hbt]
  · rcases (π' ⁻¹' {u}).eq_empty_or_nonempty with h0 | ⟨y₀, hy₀⟩
    · simp [h0]
    · refine ((Set.finite_range fun c : ZMod N => c +ᵥ y₀)).subset fun y hy => ?_
      obtain ⟨c, hc⟩ := hπ'q.apply_eq_iff_mem_orbit.1 (hy.trans hy₀.symm)
      exact ⟨c, hc⟩

variable {X P Y : Type} [TopologicalSpace X] [TopologicalSpace P] [TopologicalSpace Y]
  [AddAction ℤ X] {π : C(X, E)} {L : ℕ} [MulAction (Multiplicative (ZMod N × ZMod L)) Y]

omit [LocallyPathConnectedSpace U] in
/-- **The map of the tower to a finite cover**, onto the part over `U`, with the multiples of the
order as fibres. -/
theorem exists_towerMap (hπ : IsLocalHomeomorph π) {G₀ : X ≃ₜ X}
    (hπG : ∀ x, π (G₀ x) = π x) (hπq : ∀ x, π ((1 : ℤ) +ᵥ x) = (n : ℤ) +ᵥ π x)
    {a : singularCochain U (ZMod N) 1} {b : X → ZMod N}
    (hb : IsCocycleCover (fun e => a (singularSimplexMap 1 q₀ e)) π b)
    (hbv : ∀ x, b ((1 : ℤ) +ᵥ x) = b x) (hbG : ∀ x, b (G₀ x) = 1 + b x)
    (hq₀ : IsLocalHomeomorph q₀) (hq₀s : Surjective q₀)
    (hq₀f : ∀ e e', q₀ e = q₀ e' ↔ ∃ k : ℤ, ((n : ℤ) * k) +ᵥ e = e')
    {d : singularCochain U ℤ 1} {bd : E → ℤ}
    (hbd : ∀ e, bd (toMap e (stdSimplex.vertex 0)) + d (singularSimplexMap 1 q₀ e) =
      bd (toMap e (stdSimplex.vertex 1)))
    (hbdv : ∀ e, bd ((n : ℤ) +ᵥ e) = 1 + bd e) {e₀ : C(U, P)} (he₀ : IsOpenEmbedding e₀)
    {aP : singularCochain P (ZMod N × ZMod L) 1} {κ : U → ZMod N × ZMod L}
    (haP : ∀ e, aP (singularSimplexMap 1 e₀ e) = (a e, (d e : ZMod L)) +
      (κ (toMap e (stdSimplex.vertex 1)) - κ (toMap e (stdSimplex.vertex 0))))
    {q : C(Y, P)} {c : Y → ZMod N × ZMod L} (hc : IsCocycleCover aP q c) (hq : IsCoveringMap q)
    (hqt : ∀ (γ : Multiplicative (ZMod N × ZMod L)) y, q (γ • y) = q y)
    (hct : ∀ (γ : Multiplicative (ZMod N × ZMod L)) y, c (γ • y) = γ.toAdd + c y) :
    ∃ ψ : C(X, Y), IsLocalHomeomorph ψ ∧ (∀ x, q (ψ x) = e₀ (q₀ (π x))) ∧
      (∀ x, ψ (G₀ x) = Multiplicative.ofAdd ((1, 0) : ZMod N × ZMod L) • ψ x) ∧
      (∀ x, ψ ((1 : ℤ) +ᵥ x) = Multiplicative.ofAdd ((0, 1) : ZMod N × ZMod L) • ψ x) ∧
      (∀ x x', ψ x = ψ x' ↔
        ∃ j : ℤ, Multiplicative.ofAdd ((0, 1) : ZMod N × ZMod L) ^ j = 1 ∧ j +ᵥ x = x') ∧
      range ψ = q ⁻¹' range e₀ := by
  have : LocallyPathConnectedSpace X := hπ.locallyPathConnectedSpace
  obtain ⟨ψ, hqψ, hcψ⟩ := hc.exists_lift hq.isLocalHomeomorph (e₀.comp (q₀.comp π))
    (fun x => (b x, (bd (π x) : ZMod L)) + κ (q₀ (π x))) fun τ => by
      have h1 := hb.edge τ
      have h2 := hbd (singularSimplexMap 1 π τ)
      simp only [toMap_singularSimplexMap, ContinuousMap.comp_apply] at h2
      rw [Knot.CassonGordon.singularSimplexMap_comp, Knot.CassonGordon.singularSimplexMap_comp,
        haP]
      simp only [toMap_singularSimplexMap, ContinuousMap.comp_apply]
      rw [← h1, ← show _ = bd (π (toMap τ (stdSimplex.vertex 1))) from h2]
      ext <;> simp <;> ring
  have hψ : IsLocalHomeomorph ψ := by
    refine IsLocalHomeomorph.of_comp (g := q) ?_ hq.isLocalHomeomorph ψ.continuous
    rw [show ⇑q ∘ ⇑ψ = ⇑e₀ ∘ (⇑q₀ ∘ ⇑π) from funext hqψ]
    exact he₀.isLocalHomeomorph.comp (hq₀.comp hπ)
  have hshift : ∀ k : ℤ, ∀ e, q₀ (((n : ℤ) * k) +ᵥ e) = q₀ e := fun k e =>
    ((hq₀f e _).2 ⟨k, rfl⟩).symm
  have hπv : ∀ (k : ℤ) x, π (k +ᵥ x) = ((n : ℤ) * k) +ᵥ π x := fun k x => by
    induction k using Int.induction_on generalizing x with
    | zero => rw [mul_zero, zero_vadd, zero_vadd]
    | succ k ih => rw [add_vadd, ih, hπq, ← add_vadd, mul_add, mul_one]
    | pred k ih =>
      have h' := hπq ((-1 : ℤ) +ᵥ x)
      rw [← add_vadd, add_neg_cancel, zero_vadd] at h'
      rw [sub_eq_add_neg, add_vadd, ih, h', ← add_vadd]
      congr 1
      ring
  have hbk : ∀ (k : ℤ) x, b (k +ᵥ x) = b x := fun k x => by
    induction k using Int.induction_on generalizing x with
    | zero => rw [zero_vadd]
    | succ k ih => rw [add_vadd, ih, hbv]
    | pred k ih =>
      have h' := hbv ((-1 : ℤ) +ᵥ x)
      rw [← add_vadd, add_neg_cancel, zero_vadd] at h'
      rw [sub_eq_add_neg, add_vadd, ih, h']
  have hbdk : ∀ (k : ℤ) e, bd (((n : ℤ) * k) +ᵥ e) = k + bd e := fun k e => by
    induction k using Int.induction_on generalizing e with
    | zero => rw [mul_zero, zero_vadd, zero_add]
    | succ k ih => rw [mul_add, mul_one, add_vadd, ih, hbdv]; ring
    | pred k ih =>
      have h' := hbdv ((-(n : ℤ)) +ᵥ e)
      rw [← add_vadd, add_neg_cancel, zero_vadd] at h'
      rw [mul_sub, mul_one, sub_eq_add_neg, add_vadd, ih, h']
      ring
  refine ⟨ψ, hψ, hqψ, fun x => hc.eq_of_eq ?_ ?_, fun x => hc.eq_of_eq ?_ ?_, fun x x' => ?_, ?_⟩
  · rw [hqt, hqψ, hqψ, ContinuousMap.comp_apply, ContinuousMap.comp_apply,
      ContinuousMap.comp_apply, ContinuousMap.comp_apply, hπG]
  · rw [hct, hcψ, hcψ, hπG, hbG, toAdd_ofAdd]
    ext <;> simp
    ring
  · rw [hqt, hqψ, hqψ, ContinuousMap.comp_apply, ContinuousMap.comp_apply,
      ContinuousMap.comp_apply, ContinuousMap.comp_apply, hπq, ← mul_one (n : ℤ), hshift]
  · rw [hct, hcψ, hcψ, hπq, hbdv, ← mul_one (n : ℤ), hshift, hbv, toAdd_ofAdd]
    ext <;> simp
    ring
  · constructor
    · intro h
      have h1 : q₀ (π x) = q₀ (π x') := he₀.injective (by
        have h0 := congrArg q h
        rwa [hqψ, hqψ] at h0)
      obtain ⟨k, hk⟩ := (hq₀f _ _).1 h1
      have h2 := congrArg c h
      rw [hcψ, hcψ, h1, add_left_inj, Prod.mk.injEq, ← hk, hbdk] at h2
      refine ⟨k, ?_, hb.eq_of_eq ((hπv k x).trans hk) ((hbk k x).trans h2.1)⟩
      rw [← ofAdd_zsmul, ofAdd_eq_one]
      refine Prod.ext (by simp) ?_
      have h3 := h2.2
      push_cast at h3
      simpa using h3.symm
    · rintro ⟨k, hk, rfl⟩
      rw [← ofAdd_zsmul, ofAdd_eq_one] at hk
      have hk' : (k : ZMod L) = 0 := by simpa using congrArg Prod.snd hk
      refine hc.eq_of_eq (by rw [hqψ, hqψ, ContinuousMap.comp_apply, ContinuousMap.comp_apply,
        ContinuousMap.comp_apply, ContinuousMap.comp_apply, hπv, hshift]) ?_
      rw [hcψ, hcψ, hπv, hshift, hbdk, hbk]
      push_cast
      rw [hk', zero_add]
  · refine subset_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact ⟨q₀ (π x), (hqψ x).symm⟩
    · rintro y ⟨u, hu⟩
      obtain ⟨e, rfl⟩ := hq₀s u
      obtain ⟨k, hk⟩ := ZMod.intCast_surjective ((c y - κ (q₀ e)).2 - (bd e : ZMod L))
      obtain ⟨x, hx, hbx⟩ := hb.exists_point (((n : ℤ) * k) +ᵥ e) (c y - κ (q₀ e)).1
      refine ⟨x, hc.eq_of_eq ?_ ?_⟩
      · rw [hqψ, ContinuousMap.comp_apply, ContinuousMap.comp_apply, hx, hshift, hu]
      · rw [hcψ, hbx, hx, hbdk, hshift]
        push_cast
        rw [hk]
        ext <;> simp

end FarTopology.CG

end
