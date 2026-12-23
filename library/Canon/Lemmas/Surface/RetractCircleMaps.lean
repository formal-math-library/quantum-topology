/-
Maps to the circle on the pieces around a deformation retract.
-/
import Canon.Lemmas.BordismPresentation.Markings.Decomposition.Circles
import Canon.Lemmas.Covering.CircleMapRealisation
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.StableMappingClass.SeparatingCurve.BorderPiece
import Canon.Lemmas.Topology.BruschlinskyPairing
import Canon.Topology.DeformationRetract

/-!
# Maps to the circle around a deformation retract

Let a space retract by deformation onto a subset of the connected set `M`, and let a closed piece
`P` meet the rest of the space only in `M`.  A map from the piece to the circle that is one where
the piece meets the rest extends by one to the whole space, so it is null-homotopic there and has a
logarithm.  Hence a connected piece meets the rest in a connected set.  A compact surface on which
all maps to the circle that are one on a boundary circle have a logarithm is a disc or an annulus.

## Main results

* `Surface.exists_log_of_isDeformationRetract`: the logarithms.
* `Surface.isPreconnected_inter_of_isDeformationRetract`: the piece meets the rest in a connected
  set.
* `Surface.IsOfType.eq_zero_and_le_two`: discs and annuli.
-/

open Set Function Topology

noncomputable section

namespace Surface

section Retract

variable {N : Type*} [TopologicalSpace N] {K M P Q : Set N}

/-- A continuous real function whose exponential is one on a preconnected set is constant there. -/
private theorem eq_of_exp_eq_one {X : Type*} [TopologicalSpace X] {A : Set X}
    (hA : IsPreconnected A) (f : C(X, ℝ)) (hf : ∀ x ∈ A, Circle.exp (f x) = 1) {x y : X}
    (hx : x ∈ A) (hy : y ∈ A) :
    f x = f y := by
  have := isPreconnected_iff_preconnectedSpace.1 hA
  obtain ⟨g, hg, h⟩ := Bruschlinsky.exists_isLocallyConstant_of_exp_eq_one
    (f.comp ⟨((↑) : A → X), continuous_subtype_val⟩) fun x => hf x x.2
  have h1 := h ⟨x, hx⟩
  have h2 := h ⟨y, hy⟩
  rw [hg.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩, ← h2] at h1
  exact h1

/-- **Logarithms around a deformation retract.**  Let the space be the union of the closed sets `P`
and `Q`, which meet only in the preconnected set `M ⊆ Q`, and let it retract by deformation onto a
subset of `M`.  A map from `P` to the circle that is one on `Q` has a logarithm that is zero on
`Q`. -/
theorem exists_log_of_isDeformationRetract (hK : Topology.IsDeformationRetract K)
    (hM : IsPreconnected M) (hKM : K ⊆ M) (hMQ : M ⊆ Q) (hP : IsClosed P) (hQ : IsClosed Q)
    (hPQ : P ∪ Q = univ) (hPM : P ∩ Q ⊆ M) (u : C(P, Circle)) (hu : ∀ x : P, ↑x ∈ Q → u x = 1) :
    ∃ θ : C(P, ℝ), (∀ x, u x = Circle.exp (θ x)) ∧ ∀ x : P, ↑x ∈ Q → θ x = 0 := by
  classical
  obtain ⟨r, hr, hH⟩ := hK
  let v : N → Circle := fun x => if h : x ∈ P then u ⟨x, h⟩ else 1
  have hvP : ∀ x : P, v x = u x := fun x => dif_pos x.2
  have hvQ : ∀ x ∈ Q, v x = 1 := fun x hx => by
    by_cases h : x ∈ P
    · exact (dif_pos h).trans (hu ⟨x, h⟩ hx)
    · exact dif_neg h
  have hv : Continuous v := by
    rw [← continuousOn_univ, ← hPQ]
    refine ContinuousOn.union_of_isClosed ?_ (continuousOn_const.congr hvQ) hP hQ
    rw [continuousOn_iff_continuous_domRestrict]
    exact u.continuous.congr fun x => (hvP x).symm
  let V : C(N, Circle) := ⟨v, hv⟩
  have hnull : Bruschlinsky.IsNull V := by
    have h1 : (V.comp (ContinuousMap.id N)).Homotopic (V.comp r) :=
      (ContinuousMap.Homotopic.refl V).comp hH.homotopic
    have h2 : V.comp r = ContinuousMap.const N 1 :=
      ContinuousMap.ext fun x => hvQ _ (hMQ (hKM (hr x)))
    rw [ContinuousMap.comp_id, h2] at h1
    exact (Bruschlinsky.isNull_iff_of_homotopic h1).2 (Bruschlinsky.isNull_const 1)
  obtain ⟨F, hF⟩ := hnull
  rcases isEmpty_or_nonempty N with hN | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun x => (hN.false x.1).elim, fun x => (hN.false x.1).elim⟩
  have hm : r x₀ ∈ M := hKM (hr x₀)
  have hexp : ∀ x ∈ M, Circle.exp (F x) = 1 := fun x hx => (hF x).symm.trans (hvQ x (hMQ hx))
  refine ⟨⟨fun x => F x - F (r x₀), by fun_prop⟩, fun x => ?_, fun x hx => ?_⟩
  · show u x = Circle.exp (F x - F (r x₀))
    rw [Circle.exp_sub, hexp _ hm, div_one, ← hvP]
    exact hF x
  · exact sub_eq_zero.2 (eq_of_exp_eq_one hM F hexp (hPM ⟨x.2, hx⟩) hm)

/-- **A connected piece meets the rest in a connected set.**  Let the space be the union of the
closed sets `P` and `Q`, which meet only in the preconnected set `M ⊆ Q`, and let it retract by
deformation onto a subset of `M`.  If `P` is preconnected then so is its intersection with `Q`. -/
theorem isPreconnected_inter_of_isDeformationRetract [NormalSpace N]
    (hK : Topology.IsDeformationRetract K)
    (hM : IsPreconnected M) (hKM : K ⊆ M) (hMQ : M ⊆ Q) (hP : IsClosed P) (hQ : IsClosed Q)
    (hPQ : P ∪ Q = univ) (hPM : P ∩ Q ⊆ M) (hPc : IsPreconnected P) : IsPreconnected (P ∩ Q) := by
  rw [isPreconnected_closed_iff]
  rintro t t' ht ht' hsub ⟨a, ha, hat⟩ ⟨b, hb, hbt⟩
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed ((hP.inter hQ).inter ht)
    ((hP.inter hQ).inter ht') (disjoint_left.2 fun x hx hx' =>
      hne.subset ⟨hx.1, hx.2, hx'.2⟩)
  let u : C(P, Circle) := ⟨fun x => Circle.exp (2 * Real.pi * f x), by fun_prop⟩
  obtain ⟨θ, hθ, hθ0⟩ := exists_log_of_isDeformationRetract hK hM hKM hMQ hP hQ hPQ hPM u
    fun x hx => by
      rcases hsub ⟨x.2, hx⟩ with h | h
      · simp [u, hf0 ⟨⟨x.2, hx⟩, h⟩]
      · simp [u, hf1 ⟨⟨x.2, hx⟩, h⟩, Circle.exp_two_pi]
  have := isPreconnected_iff_preconnectedSpace.1 hPc
  have h := eq_of_exp_eq_one isPreconnected_univ
    (⟨fun x => θ x - 2 * Real.pi * f x, by fun_prop⟩ : C(P, ℝ)) (fun x _ => by
      show Circle.exp (θ x - 2 * Real.pi * f x) = 1
      rw [Circle.exp_sub, ← hθ]
      exact div_self' _) (mem_univ ⟨a, ha.1⟩) (mem_univ ⟨b, hb.1⟩)
  have h0 : f a = 0 := hf0 ⟨ha, hat⟩
  have h1 : f b = 1 := hf1 ⟨hb, hbt⟩
  simp only [ContinuousMap.coe_mk, hθ0 ⟨a, ha.1⟩ ha.2, hθ0 ⟨b, hb.1⟩ hb.2, h0, h1] at h
  have := Real.pi_pos
  linarith

end Retract

/-- Unless the surface is a disc or an annulus, some nonzero homomorphism of its group to the
integers is zero on a given boundary circle. -/
theorem exists_hom_peripheralWord_eq_one {h m : ℕ} (hm : h ≠ 0 ∨ 1 < m) (i : Fin (m + 1)) :
    ∃ χ : FreeGroup ((Fin h ⊕ Fin h) ⊕ Fin m) →* Multiplicative ℤ,
      χ ≠ 1 ∧ χ (peripheralWord h m i) = 1 := by
  have hrel : ∀ χ : FreeGroup ((Fin h ⊕ Fin h) ⊕ Fin m) →* Multiplicative ℤ,
      χ (FreeGroup.map Sum.inl (surfaceRelator h)) = 1 := fun χ => by
    rw [← MonoidHom.comp_apply, surfaceRelator, map_list_prod, List.map_ofFn]
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 hx
    simp
  -- the values on the generators of the circles
  have key : ∀ (a : Fin h ⊕ Fin h → Multiplicative ℤ) (v : Fin m → Multiplicative ℤ),
      (∀ k : Fin m, i = k.castSucc → v k = 1) → (i = Fin.last m → ∏ k, v k = 1) →
      FreeGroup.lift (Sum.elim a v) (peripheralWord h m i) = 1 := fun a v h1 h2 => by
    induction i using Fin.lastCases with
    | last =>
      rw [peripheralWord_last, map_inv, map_mul, hrel, one_mul, map_list_prod, List.map_ofFn,
        List.prod_ofFn, inv_eq_one]
      simpa using h2 rfl
    | cast k => simpa using h1 k rfl
  rcases hm with hh | hm
  · let a : Fin h ⊕ Fin h → Multiplicative ℤ := fun _ => Multiplicative.ofAdd 1
    refine ⟨FreeGroup.lift (Sum.elim a fun _ => 1), fun h1 => ?_, key a _ (by simp) (by simp)⟩
    have := DFunLike.congr_fun h1 (FreeGroup.of (Sum.inl (Sum.inl ⟨0, Nat.pos_of_ne_zero hh⟩)))
    simp [a] at this
  · -- two circles
    obtain ⟨v, ⟨k, hk⟩, h1, h2⟩ : ∃ v : Fin m → Multiplicative ℤ, (∃ k, v k ≠ 1) ∧
        (∀ k : Fin m, i = k.castSucc → v k = 1) ∧ (i = Fin.last m → ∏ k, v k = 1) := by
      induction i using Fin.lastCases with
      | last =>
        let k₀ : Fin m := ⟨0, by omega⟩
        let k₁ : Fin m := ⟨1, hm⟩
        have h01 : k₀ ≠ k₁ := by simp [k₀, k₁]
        refine ⟨Pi.mulSingle k₀ (Multiplicative.ofAdd 1) *
          Pi.mulSingle k₁ (Multiplicative.ofAdd (-1)), ⟨k₀, ?_⟩, fun k hk => ?_, fun _ => ?_⟩
        · simp [h01]
        · exact absurd hk.symm (Fin.castSucc_lt_last k).ne
        · simp only [Pi.mul_apply, Finset.prod_mul_distrib, Finset.prod_pi_mulSingle']
          simp
      | cast l =>
        obtain ⟨k, hk⟩ : ∃ k : Fin m, k ≠ l := by
          have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 hm
          exact exists_ne l
        refine ⟨Pi.mulSingle k (Multiplicative.ofAdd 1), ⟨k, by simp⟩, fun j hj => ?_,
          fun h => absurd h (Fin.castSucc_lt_last l).ne⟩
        rw [← Fin.castSucc_injective _ hj]
        exact Pi.mulSingle_eq_of_ne hk.symm _
    refine ⟨FreeGroup.lift (Sum.elim (fun _ => 1) v), fun h3 => hk ?_, key _ v h1 h2⟩
    simpa using DFunLike.congr_fun h3 (FreeGroup.of (Sum.inr k))

variable {P : Type*} [TopologicalSpace P] {h n : ℕ}

/-- **Discs and annuli.**  If every map of a compact surface to the circle that is one on a boundary
circle has a logarithm, the surface is a disc or an annulus. -/
theorem IsOfType.eq_zero_and_le_two (hP : IsOfType P h n 0) {c : C(Circle, P)} (hc : Injective c)
    (hcb : ∀ z, ¬ IsPlanarAt (c z))
    (hnull : ∀ u : C(P, Circle), (∀ z, u (c z) = 1) → Bruschlinsky.IsNull u) : h = 0 ∧ n ≤ 2 := by
  have := hP.t2Space
  have := hP.compactSpace
  have := hP.pathConnectedSpace
  have := hP.locallyPathConnectedSpace
  obtain ⟨δ, hδ, hδi, hδb, hδd, hδcov⟩ := BordismPresentation.Markings.exists_boundary_circles hP
  obtain ⟨i, hi⟩ := BordismPresentation.Markings.exists_range_eq_of_subset_iUnion hδ hδi hδd
    c.continuous hc (by
      rintro _ ⟨z, rfl⟩
      obtain ⟨i, w, hw⟩ := hδcov _ (hcb z)
      exact mem_iUnion.2 ⟨i, w, hw.symm⟩)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.2; omega⟩
  obtain ⟨Φ, hΦ⟩ := StableMappingClass.exists_mulEquiv_circles hP (fun k => ⟨δ k, hδ k⟩) hδi hδb hδd
    (c 1)
  by_contra hne
  obtain ⟨χ, hχ, hχi⟩ := exists_hom_peripheralWord_eq_one (h := h) (m := m) (by omega) i
  obtain ⟨f, hf⟩ := Circle.exists_fundamentalGroupEquiv_map_eq (M := P)
    hP.semilocallySimplyConnected (χ.comp (Φ : FundamentalGroup P (c 1) →* _))
  obtain ⟨ε, y, hy, hyw⟩ := hΦ i
  have hdeg : Circle.degree (f.comp ⟨δ i, hδ i⟩) = 0 := by
    have h1 := (Circle.representsLoop_iff _ _).1 (hy.map f)
    rw [hf, MonoidHom.comp_apply, MonoidHom.coe_coe, hyw, map_zpow, hχi, one_zpow] at h1
    exact (Multiplicative.ofAdd.injective h1).symm
  obtain ⟨φ, hφ⟩ := Bruschlinsky.isNull_iff_degree_eq_zero.2 hdeg
  obtain ⟨θ, hθ⟩ := φ.exists_extension' (e := δ i) ((hδ i).isClosedEmbedding (hδi i))
  have hθ' : ∀ w, θ (δ i w) = φ w := congrFun hθ
  obtain ⟨F, hF⟩ := hnull ⟨fun x => f x / Circle.exp (θ x), by fun_prop⟩ fun z => by
    obtain ⟨w, hw⟩ := hi.subset (mem_range_self z)
    have h1 : f (δ i w) = Circle.exp (φ w) := hφ w
    show f (c z) / Circle.exp (θ (c z)) = 1
    rw [← hw, hθ', h1, div_self']
  have hf1 := Bruschlinsky.loopDegree_eq_one_of_isNull (c 1) (u := f) ⟨F + θ, fun x => by
    have h1 : f x / Circle.exp (θ x) = Circle.exp (F x) := hF x
    rw [ContinuousMap.add_apply, Circle.exp_add, ← h1, div_mul_cancel]⟩
  refine hχ (MonoidHom.ext fun w => ?_)
  obtain ⟨g, rfl⟩ := Φ.surjective w
  exact (hf g).symm.trans (DFunLike.congr_fun hf1 g)

end Surface
