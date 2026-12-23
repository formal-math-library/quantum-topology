import Canon.Models.RoundUnknot

noncomputable section

open Set LaurentPolynomial unitInterval Real

namespace ConcentricCirclesModel

open RoundUnknotModel

/-- The diagram of `n` concentric round circles of distinct radii `r i > 0` about the origin of
the plane, at height `0`, the circle `i` parametrised by `t ↦ ((r i cos 2πt, r i sin 2πt), 0)`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 5.
-/
def concentricDiagram (n : ℕ) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i)
    (hinj : Function.Injective r) : Khovanov.PlaneDiagram where
  n := n
  toFun i := circleFun (r i)
  smooth _ := by unfold circleFun; fun_prop
  periodic _ t := by simp only [circleFun, mul_add, mul_one, cos_add_two_pi, sin_add_two_pi]
  eq i j s t h := by
    have h1 : r i * cos (2 * π * s) = r j * cos (2 * π * t) := congrArg (·.1.1) h
    have h2 : r i * sin (2 * π * s) = r j * sin (2 * π * t) := congrArg (·.1.2) h
    have a := sin_sq_add_cos_sq (2 * π * s)
    have b := sin_sq_add_cos_sq (2 * π * t)
    have e : r i ^ 2 = r j ^ 2 := by
      linear_combination (r i * cos (2 * π * s) + r j * cos (2 * π * t)) * h1 +
        (r i * sin (2 * π * s) + r j * sin (2 * π * t)) * h2 - r i ^ 2 * a + r j ^ 2 * b
    obtain rfl : i = j := hinj ((sq_eq_sq₀ (hr i).le (hr j).le).1 e)
    exact ⟨rfl, exists_int_of_sin_cos (mul_left_cancel₀ (hr i).ne' h2)
      (mul_left_cancel₀ (hr i).ne' h1)⟩
  deriv_ne_zero i t := by
    show deriv (fun t => (circleFun (r i) t).1) t ≠ 0
    rw [(hasDerivAt_circleFun (r i) t).deriv]
    intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2
    have hk : r i * (2 * π) ≠ 0 := mul_ne_zero (hr i).ne' (by positivity)
    have hs : sin (2 * π * t) = 0 := by
      have e : r i * (2 * π) * sin (2 * π * t) = 0 := by linear_combination -h1
      exact (mul_eq_zero.1 e).resolve_left hk
    have hc : cos (2 * π * t) = 0 := by
      have e : r i * (2 * π) * cos (2 * π * t) = 0 := by linear_combination h2
      exact (mul_eq_zero.1 e).resolve_left hk
    have := sin_sq_add_cos_sq (2 * π * t)
    rw [hs, hc] at this
    norm_num at this
  no_triple _ _ _ _ _ _ h _ := Or.inl (Prod.ext h rfl)
  transverse _ _ _ _ h hne := (hne (Prod.ext h rfl)).elim
  finite := Set.finite_empty.subset fun _ ⟨_, _, _, _, hs, ht, hne⟩ =>
    hne (Prod.ext (hs.trans ht.symm) rfl)

variable {n : ℕ} {r : Fin n → ℝ} {hr : ∀ i, 0 < r i} {hinj : Function.Injective r}

/-- The concentric diagram has no crossing.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 5.
-/
theorem concentricDiagram_crossings : (concentricDiagram n r hr hinj).crossings = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ ⟨_, _, _, _, hs, ht, hne⟩ =>
    hne (Prod.ext (hs.trans ht.symm) rfl)

/-- The velocity of the circle `i` of the concentric diagram, `2π r_i (-sin 2πt, cos 2πt)`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 5.
-/
theorem concentricDiagram_velocity (i : Fin (concentricDiagram n r hr hinj).n) (t : ℝ) :
    (concentricDiagram n r hr hinj).velocity i t =
      (r i * (-sin (2 * π * t) * (2 * π)), r i * (cos (2 * π * t) * (2 * π))) :=
  (hasDerivAt_circleFun (r i) t).deriv

/-- The only resolution of the concentric diagram, its picture, has exactly `n` connected
components: the circles, told apart by the distance to the origin.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 5.
-/
theorem concentricDiagram_numCircles : (concentricDiagram n r hr hinj).numCircles ∅ = n := by
  set D := concentricDiagram n r hr hinj with hD
  have hcr : D.crossings = ∅ := concentricDiagram_crossings
  have hres : ∀ C, D.IsResolution ∅ C → C = D.image := by
    rintro C ⟨-, K, -, hC, -⟩
    simpa only [hcr, mem_empty_iff_false, iUnion_of_empty, iUnion_empty, sdiff_empty] using hC
  have hex : D.IsResolution ∅ D.image :=
    ⟨by simp only [Finset.coe_empty, empty_subset], fun _ => ∅,
      by rw [hcr]; exact pairwiseDisjoint_empty, rfl,
      fun x hx => by rw [hcr] at hx; exact hx.elim⟩
  rw [Khovanov.PlaneDiagram.numCircles,
    hres _ (Classical.epsilon_spec (p := D.IsResolution ∅) ⟨_, hex⟩), CurveDiagram.ncomp]
  have hmem : ∀ p : D.image, ∃ i t, (circleFun (r i) t).1 = p.1 := fun p => by
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 p.2
    exact ⟨i, t, ht⟩
  have hg : ∀ i t, (circleFun (r i) t).1.1 ^ 2 + (circleFun (r i) t).1.2 ^ 2 = r i ^ 2 := by
    intro i t
    simp only [circleFun, mul_pow]
    rw [← mul_add, cos_sq_add_sin_sq, mul_one]
  have hsq : Function.Injective fun i => r i ^ 2 := fun i j h =>
    hinj ((sq_eq_sq₀ (hr i).le (hr j).le).1 h)
  let U : Fin n → Set D.image := fun i => {p | p.1.1 ^ 2 + p.1.2 ^ 2 = r i ^ 2}
  have hU : ∀ i, U i =
      ⋂ j ∈ Finset.univ.erase i, {p : D.image | p.1.1 ^ 2 + p.1.2 ^ 2 ≠ r j ^ 2} := by
    intro i
    ext p
    simp only [U, mem_ofPred_eq, mem_iInter, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro h j hj e
      exact hj (hsq (e.symm.trans h))
    · intro h
      obtain ⟨j, t, ht⟩ := hmem p
      have e := hg j t
      rw [ht] at e
      by_cases hij : j = i
      · rw [← hij]
        exact e
      · exact (h j hij e).elim
  have hclopen : ∀ i, IsClopen (U i) := fun i =>
    ⟨isClosed_eq (by fun_prop) continuous_const, by
      rw [hU i]
      exact isOpen_biInter_finset fun j _ => isOpen_ne_fun (by fun_prop) continuous_const⟩
  have hdisj : Pairwise (Function.onFun Disjoint U) := fun i j hij =>
    Set.disjoint_left.2 fun p h1 h2 => hij (hsq ((h1 : _ = _).symm.trans h2))
  have hunion : ⋃ i, U i = univ := by
    refine eq_univ_of_forall fun p => mem_iUnion.2 ?_
    obtain ⟨j, t, ht⟩ := hmem p
    refine ⟨j, ?_⟩
    show p.1.1 ^ 2 + p.1.2 ^ 2 = r j ^ 2
    rw [← ht]
    exact hg j t
  have hconn : ∀ i, IsConnected (U i) := by
    intro i
    let g : ℝ → D.image := fun t => ⟨(circleFun (r i) t).1, mem_iUnion.2 ⟨i, t, rfl⟩⟩
    have hgc : Continuous g := by
      refine Continuous.subtype_mk ?_ _
      unfold circleFun
      fun_prop
    have hUg : U i = range g := by
      ext p
      constructor
      · intro hp
        obtain ⟨j, t, ht⟩ := hmem p
        have e := hg j t
        rw [ht] at e
        obtain rfl : j = i := hsq (e.symm.trans hp)
        exact ⟨t, Subtype.ext ht⟩
      · rintro ⟨t, rfl⟩
        exact hg i t
    rw [hUg]
    exact isConnected_range hgc
  rw [Nat.card_congr (ConnectedComponents.equivOfIsClopenOfIsConnected hclopen hdisj hunion
    hconn), Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The Kauffman bracket of the concentric diagram of `n` circles is `(-A² - A⁻²)ⁿ`: no crossing,
and its only resolution has `n` circles. Computed through the state sum.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 5.
-/
theorem concentricDiagram_kauffmanBracket :
    (concentricDiagram n r hr hinj).kauffmanBracket = (-T 2 - T (-2)) ^ n := by
  have hcr : (concentricDiagram n r hr hinj).crossings = ∅ := concentricDiagram_crossings
  have hF : (concentricDiagram n r hr hinj).crossingFinset = ∅ :=
    Finset.eq_empty_of_forall_notMem fun x hx => by
      have hx' : x ∈ (concentricDiagram n r hr hinj).crossings :=
        (Set.Finite.mem_toFinset (s := (concentricDiagram n r hr hinj).crossings) _).1 hx
      rw [hcr] at hx'
      exact hx'
  rw [Khovanov.PlaneDiagram.kauffmanBracket, hF]
  simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, Nat.cast_zero,
    mul_zero, sub_zero, T_zero, concentricDiagram_numCircles, one_mul]

/-- The scaling `p ↦ a p` of `ℝ³` about the origin.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 5.
-/
def scaleMap (a : ℝ) : C(ℝ × ℝ × ℝ, ℝ × ℝ × ℝ) := ⟨fun p => a • p, continuous_const_smul a⟩

/-- The framed link `L` scaled by `a > 0` about the origin: each thickened annulus composed with
`scaleMap a`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 5.
-/
def scaleLink (L : FramedLink (ℝ × ℝ × ℝ)) (a : ℝ) (ha : 0 < a) : FramedLink (ℝ × ℝ × ℝ) where
  ι := L.ι
  toFun k := (scaleMap a).comp (L.toFun k)
  injective _ _ h := L.injective (smul_right_injective (ℝ × ℝ × ℝ) ha.ne' h)

/-- A framed link is isotopic (`FramedLink.Isotopic`) to its scaling by `a > 0`: the homotopy
`(t, p) ↦ (1 - t + t a) p` from the identity to `scaleMap a` runs through homeomorphisms, and
`scaleMap a` carries the ribbon of `L` onto that of `scaleLink L a ha`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 5.
-/
theorem isotopic_scaleLink (L : FramedLink (ℝ × ℝ × ℝ)) (a : ℝ) (ha : 0 < a) :
    L.Isotopic (scaleLink L a ha) := by
  have hc : ∀ t : I, (1 - (t : ℝ) + t * a) ≠ 0 := fun t => by
    have h0 := t.2.1
    have h1 := t.2.2
    rcases eq_or_lt_of_le h1 with h | h
    · rw [h]
      linarith
    · nlinarith [mul_nonneg h0 ha.le]
  refine ⟨scaleMap a, ⟨{ toFun := fun x => (1 - (x.1 : ℝ) + x.1 * a) • x.2
                         continuous_toFun := by fun_prop
                         map_zero_left := fun p => by simp
                         map_one_left := fun p => by simp [scaleMap]
                         prop' := fun t => ⟨Homeomorph.smulOfNeZero _ (hc t), rfl⟩ }⟩, ?_⟩
  ext p
  constructor
  · rintro ⟨q, ⟨k, θ, s, rfl⟩, rfl⟩
    exact ⟨k, θ, s, rfl⟩
  · rintro ⟨k, θ, s, rfl⟩
    exact ⟨_, ⟨k, θ, s, rfl⟩, rfl⟩

end ConcentricCirclesModel
