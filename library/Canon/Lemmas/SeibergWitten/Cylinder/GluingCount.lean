/-
The count of monopoles on a long neck is the product of the series of the two sides.
-/
import Canon.Lemmas.GroupRing.ConeSeries.Expansion
import Canon.Lemmas.GroupRing.ConeSeries.Product
import Canon.Lemmas.SeibergWitten.GaugeGroup.Monopole

/-!
# The count on a long neck

Let the two sides of a neck have monopoles `Zᵢ` with classes in `Gᵢ` and signs, finitely many
below each level.  If for long necks the monopoles of the structure of index `h` are, up to
gauge, the pairs whose classes add up to `h` after a shift, with sign the product of the signs
times a constant, then the counts of the structures are the product of the two series.  When one
side is a solid torus, whose monopoles are one in each degree, the series of the other side is
`± (core - 1)` times the counts.

## Main results

* `SeibergWitten.IsMonopoleCount.eq_finsum`: the count from a list of representatives.
* `SeibergWitten.Gluing.eq_seriesAction_of_eventually_glued`: the gluing rule.
* `SeibergWitten.Gluing.mapSeries_eq_seriesAction_of_solidTorus`,
  `SeibergWitten.Gluing.mapSeries_eq_seriesAction_of_solidTorus_neg`: the filling rule, for a
  core of positive and of negative level.
-/

open Filter Set GroupRing AddMonoidAlgebra Module
open scoped Manifold ContDiff

noncomputable section

namespace SeibergWitten

namespace Gluing

variable {G G₁ G₂ Z₁ Z₂ : Type*} [AddCommGroup G] [AddCommGroup G₁] [AddCommGroup G₂]
  {φ : G →+ ℤ} {i₁ : G₁ →+ G} {i₂ : G₂ →+ G} {cls₁ : Z₁ → G₁} {cls₂ : Z₂ → G₂}

/-- Only finitely many pairs of classes of two sides add up to a given class, if each side has
finitely many below each level. -/
theorem finite_splittings (h₁ : ∀ k, {z | φ (i₁ (cls₁ z)) ≤ k}.Finite)
    (h₂ : ∀ k, {z | φ (i₂ (cls₂ z)) ≤ k}.Finite) (s h : G) :
    {p : Z₁ × Z₂ | s + (i₁ (cls₁ p.1) + i₂ (cls₂ p.2)) = h}.Finite := by
  have e₁ : IsFiniteBelow (fun z => φ (i₁ (cls₁ z))) fun _ : Z₁ => (1 : ℤ) :=
    fun k => (h₁ k).subset fun z hz => hz.2
  have e₂ : IsFiniteBelow (fun z => φ (i₂ (cls₂ z))) fun _ : Z₂ => (1 : ℤ) :=
    fun k => (h₂ k).subset fun z hz => hz.2
  refine ((e₁.prodSeries e₂) (φ h - φ s)).subset fun p hp => ⟨by simp, ?_⟩
  have e := congrArg φ (show s + (i₁ (cls₁ p.1) + i₂ (cls₂ p.2)) = h from hp)
  rw [map_add, map_add] at e
  linarith

/-- The coefficient of the shifted product of the series of two sides is the sum over the
splittings. -/
theorem seriesAction_product_apply (h₁ : ∀ k, {z | φ (i₁ (cls₁ z)) ≤ k}.Finite)
    (h₂ : ∀ k, {z | φ (i₂ (cls₂ z)) ≤ k}.Finite) (σ₁ : Z₁ → ℤ) (σ₂ : Z₂ → ℤ) (s h : G) (c : ℤ) :
    seriesAction (single s c)
        (mapSeries (i₁.coprod i₂) (prodSeries (mapSeries cls₁ σ₁) (mapSeries cls₂ σ₂))) h =
      ∑ᶠ p : {p : Z₁ × Z₂ // s + (i₁ (cls₁ p.1) + i₂ (cls₂ p.2)) = h},
        c * (σ₁ p.1.1 * σ₂ p.1.2) := by
  have f₁ : IsFiniteBelow (fun z => φ (i₁ (cls₁ z))) σ₁ := fun k => (h₁ k).subset fun z hz => hz.2
  have f₂ : IsFiniteBelow (fun z => φ (i₂ (cls₂ z))) σ₂ := fun k => (h₂ k).subset fun z hz => hz.2
  have f₁₂ : IsFiniteBelow
      (fun p : Z₁ × Z₂ => φ ((i₁.coprod i₂) (Prod.map cls₁ cls₂ p))) (prodSeries σ₁ σ₂) := by
    simpa [map_add] using f₁.prodSeries f₂
  rw [seriesAction_single,
    ← mapSeries_prodMap
      (fun a => f₁.finite_fibre_of_factor (π := cls₁) (ψ := fun a => φ (i₁ a)) a)
      (fun a => f₂.finite_fibre_of_factor (π := cls₂) (ψ := fun a => φ (i₂ a)) a),
    mapSeries_comp fun a => f₁₂.finite_fibre_of_factor
      (π := fun p => (i₁.coprod i₂) (Prod.map cls₁ cls₂ p)) (ψ := φ) a,
    mapSeries_eq_sum (finite_splittings h₁ h₂ s h).toFinset
      (fun p _ hp => (Set.Finite.mem_toFinset _).2 (show s + _ = h by
        simp only [AddMonoidHom.coprod_apply, Prod.map_fst, Prod.map_snd] at hp
        rw [hp, add_sub_cancel]))
      (fun p hp => by
        have e : s + (i₁ (cls₁ p.1) + i₂ (cls₂ p.2)) = h :=
          (finite_splittings h₁ h₂ s h).mem_toFinset.1 hp
        simp only [AddMonoidHom.coprod_apply, Prod.map_fst, Prod.map_snd]
        rw [← e, add_sub_cancel_left]),
    Finset.mul_sum]
  refine Eq.symm ((finsum_subtype_eq_finsum_cond
    (f := fun p : Z₁ × Z₂ => c * (σ₁ p.1 * σ₂ p.2))
    (fun p : Z₁ × Z₂ => s + (i₁ (cls₁ p.1) + i₂ (cls₂ p.2)) = h)).trans ?_)
  exact finsum_mem_eq_finite_toFinset_sum _ (finite_splittings h₁ h₂ s h)

/-- The series of one point in each degree `b + n g` is killed to a monomial by `g - 1`. -/
theorem seriesAction_sub_one_geometric {g b : G₂} {ψ : G₂ →+ ℤ} (hg : 0 < ψ g) (ε : ℤ) :
    seriesAction (single g 1 - 1) (mapSeries (fun n : ℕ => b + n • g) fun _ => ε) =
      ⇑(single b (-ε)).coeff := by
  classical
  have hinj : Function.Injective fun n : ℕ => b + n • g := fun m n hmn => by
    have := congrArg ψ (add_left_cancel hmn)
    simpa [hg.ne'] using this
  have hval : ∀ n : ℕ, mapSeries (fun n : ℕ => b + n • g) (fun _ => ε) (b + n • g) = ε := fun n =>
    mapSeries_eq_apply (π := fun n : ℕ => b + n • g) (a₀ := n) fun _ _ h => hinj h
  have hzero : ∀ a, (∀ n : ℕ, b + n • g ≠ a) →
      mapSeries (fun n : ℕ => b + n • g) (fun _ => ε) a = 0 := fun a ha => by
    by_contra h
    obtain ⟨n, -, hn⟩ := exists_of_mapSeries_ne_zero h
    exact ha n hn
  funext a
  rw [seriesAction_single_sub_one, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases ha : ∃ n : ℕ, b + n • g = a
  · obtain ⟨n, rfl⟩ := ha
    rcases n with _ | n
    · rw [hval, hzero (b + 0 • g - g) fun m hm => ?_, if_pos (by simp), zero_sub]
      have := congrArg ψ hm
      simp only [map_add, map_sub, map_nsmul, nsmul_eq_mul, Nat.cast_zero, zero_mul, add_zero]
        at this
      nlinarith [mul_nonneg (Int.natCast_nonneg m) hg.le]
    · rw [hval, succ_nsmul, ← add_assoc, add_sub_cancel_right, hval, sub_self, if_neg]
      intro h
      have := congrArg ψ h
      simp only [map_add, map_nsmul, nsmul_eq_mul] at this
      nlinarith [mul_nonneg (Int.natCast_nonneg n) hg.le]
  · push Not at ha
    rw [hzero a ha, hzero (a - g) fun m hm => ha (m + 1) (by
      rw [succ_nsmul, ← add_assoc, hm, sub_add_cancel]), sub_zero, if_neg]
    intro h
    exact ha 0 (by simp [h])

/-- The series of one point in each degree `b + n g` is finite below. -/
theorem finite_geometric_le {g b : G₂} {ψ : G₂ →+ ℤ} (hg : 0 < ψ g) (k : ℤ) :
    {n : ℕ | ψ (b + n • g) ≤ k}.Finite :=
  (Set.finite_le_nat (k - ψ b).toNat).subset fun n hn => by
    simp only [Set.mem_ofPred_eq, map_add, map_nsmul, nsmul_eq_mul] at hn ⊢
    have h2 : (n : ℤ) ≤ n * ψ g := le_mul_of_one_le_right (by positivity) hg
    omega

variable {f : G₁ → ℤ} {J : G → ℤ} {g b : G₂} {s : G} {c ε : ℤˣ}

/-- **The filling rule.**  If `J` is the product of the series `f` of a side with that of a solid
torus, one point in each degree `b + n g` with `g` of positive level, then the push-forward of
`f` is `± (g - 1) J`, shifted. -/
theorem mapSeries_eq_seriesAction_of_solidTorus (hf : IsFiniteBelow (φ.comp i₁) f)
    (hg : 0 < φ (i₂ g))
    (hJ : J = seriesAction (single s (c : ℤ)) (mapSeries (i₁.coprod i₂)
      (prodSeries f (mapSeries (fun n : ℕ => b + n • g) fun _ => (ε : ℤ))))) :
    mapSeries i₁ f =
      seriesAction (single (-(s + i₂ b)) ((-(c * ε) : ℤˣ) : ℤ) * (single (i₂ g) 1 - 1)) J := by
  classical
  set n₂ := mapSeries (fun n : ℕ => b + n • g) fun _ => (ε : ℤ)
  have hn₂ : IsFiniteBelow (φ.comp i₂) n₂ :=
    IsFiniteBelow.mapSeries (π := fun n : ℕ => b + n • g) (ψ := φ.comp i₂)
      fun k => (finite_geometric_le (ψ := φ.comp i₂) hg k).subset fun n hn => hn.2
  have hF : IsFiniteBelow (φ.comp (i₁.coprod i₂)) (prodSeries f n₂) := by
    have h := hf.prodSeries hn₂
    simpa [AddMonoidHom.comp_apply, map_add, Function.comp_def] using h
  -- multiplying the series of the solid torus by `g - 1` leaves a monomial
  have key : seriesAction (single (i₂ g) 1 - 1)
      (mapSeries (i₁.coprod i₂) (prodSeries f n₂)) =
        fun h => -(ε : ℤ) * mapSeries i₁ f (h - i₂ b) := by
    have hmap : (single (i₂ g) 1 - 1 : AddMonoidAlgebra ℤ G) =
        mapDomain (i₁.coprod i₂) (single ((0 : G₁), g) 1 - 1) := by
      simp [← mapDomainRingHom_apply, map_sub, mapDomainRingHom]
    have hprod : seriesAction (single ((0 : G₁), g) 1 - 1) (prodSeries f n₂) =
        prodSeries f ⇑(single b (-(ε : ℤ))).coeff := by
      funext p
      rw [seriesAction_single_sub_one, prodSeries_apply, prodSeries_apply, prodSeries_apply,
        ← seriesAction_sub_one_geometric (ψ := φ.comp i₂) hg (ε : ℤ),
        seriesAction_single_sub_one]
      simp [Prod.fst_sub, Prod.snd_sub, mul_sub, n₂]
    rw [hmap, ← mapSeries_seriesAction hF, hprod]
    funext h
    have hs : (Function.support f ∩ i₁ ⁻¹' {h - i₂ b}).Finite :=
      hf.finite_fibre_of_factor (π := i₁) (ψ := φ) _
    rw [mapSeries_eq_sum (hs.toFinset.map ⟨fun a => (a, b), fun _ _ e => (Prod.mk.inj e).1⟩),
      mapSeries_eq_sum hs.toFinset (fun a ha hh => hs.mem_toFinset.2 ⟨ha, hh⟩)
        (fun a ha => (hs.mem_toFinset.1 ha).2), Finset.sum_map, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun a _ => ?_
      show f a * (single b (-(ε : ℤ))).coeff b = -(ε : ℤ) * f a
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, mul_comm]
    · rintro ⟨a, a'⟩ ha hh
      have hb : a' = b := by
        by_contra h0
        exact ha (by simp [Ne.symm h0])
      subst hb
      simp only [AddMonoidHom.coprod_apply] at hh
      exact Finset.mem_map.2 ⟨a, hs.mem_toFinset.2
        ⟨left_ne_zero_of_mul ha, by simp [← hh]⟩, rfl⟩
    · rintro p hp
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hp
      have := (hs.mem_toFinset.1 ha).2
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at this
      show i₁ a + i₂ b = h
      rw [this, sub_add_cancel]
  funext h
  rw [hJ, ← Module.End.mul_apply, ← map_mul, mul_right_comm, single_mul_single, map_mul,
    Module.End.mul_apply, key, seriesAction_single]
  have hsq : ((-(c * ε) : ℤˣ) : ℤ) * (c : ℤ) * -(ε : ℤ) = 1 := by
    rcases Int.units_eq_one_or c with rfl | rfl <;> rcases Int.units_eq_one_or ε with rfl | rfl <;>
      simp
  rw [← mul_assoc, hsq, one_mul, show h - (-(s + i₂ b) + s) - i₂ b = h by abel]

/-- **The filling rule for a core of negative level.**  With `core = -g` the push-forward of the
series of the side is `± (core - 1) J`, shifted. -/
theorem mapSeries_eq_seriesAction_of_solidTorus_neg (hf : IsFiniteBelow (φ.comp i₁) f)
    (hg : 0 < φ (i₂ g))
    (hJ : J = seriesAction (single s (c : ℤ)) (mapSeries (i₁.coprod i₂)
      (prodSeries f (mapSeries (fun n : ℕ => b + n • g) fun _ => (ε : ℤ))))) :
    mapSeries i₁ f = seriesAction
      (single (i₂ g - (s + i₂ b)) ((c * ε : ℤˣ) : ℤ) * (single (-(i₂ g)) 1 - 1)) J := by
  rw [mapSeries_eq_seriesAction_of_solidTorus hf hg hJ]
  congr 2
  rw [mul_sub, mul_sub, mul_one, mul_one, single_mul_single, single_mul_single,
    show i₂ g - (s + i₂ b) + -(i₂ g) = -(s + i₂ b) by abel,
    show -(s + i₂ b) + i₂ g = i₂ g - (s + i₂ b) by abel]
  simp only [Units.val_neg, mul_one, single_neg]
  abel

end Gluing

section Count

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]

/-- **The count from a list of representatives**: it is the sum of their signs. -/
theorem IsMonopoleCount.eq_finsum {e : Fin 3 → (x : M) → TangentSpace I x}
    {he : IsLocalFrameOn I E ∞ e univ} {u : (x : M) → TangentSpace I x}
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {n : ℤ}
    (h : IsMonopoleCount he u η n) {Z : Type*} [Finite Z] (r : Z → Configuration he)
    (hr : ∀ z, IsMonopole he u η (r z))
    (hu : ∀ c, IsMonopole he u η c → ∃! z, GaugeEquivalent he u c (r z)) :
    n = ∑ᶠ z, monopoleSign he u (r z) := by
  classical
  cases nonempty_fintype Z
  have hinj : Function.Injective r := fun z z' e => (hu _ (hr z)).unique
    (gaugeEquivalent_refl_of_compactSpace h.1 _) (e ▸ gaugeEquivalent_refl_of_compactSpace h.1 _)
  rw [h.2.2 (Finset.univ.image r) (by simp [hr]) fun c hc => ?_,
    Finset.sum_image fun z _ z' _ e => hinj e, finsum_eq_sum_of_fintype]
  obtain ⟨z, hz, huniq⟩ := hu c hc
  refine ⟨r z, ⟨Finset.mem_image_of_mem r (Finset.mem_univ z), hz⟩, ?_⟩
  rintro _ ⟨hy, hcy⟩
  obtain ⟨z', -, rfl⟩ := Finset.mem_image.1 hy
  rw [huniq z' hcy]

variable {G G₁ G₂ Z₁ Z₂ L : Type*} [AddCommGroup G] [AddCommGroup G₁] [AddCommGroup G₂]
  {φ : G →+ ℤ} {i₁ : G₁ →+ G} {i₂ : G₂ →+ G} {cls₁ : Z₁ → G₁} {cls₂ : Z₂ → G₂}
  {σ₁ : Z₁ → ℤ} {σ₂ : Z₂ → ℤ} {s : G} {c : ℤ} {l : Filter L} [l.NeBot]

/-- **The gluing rule.**  For every class `h` let, for long necks, the monopoles of the structure
of `h` be represented by the pairs of monopoles of the sides whose classes add up to `h` after
the shift `s`, with sign the product of the signs times `c`, and let `J h` be their count.  Then
`J` is the shifted product of the series of the sides. -/
theorem Gluing.eq_seriesAction_of_eventually_glued
    (h₁ : ∀ k, {z | φ (i₁ (cls₁ z)) ≤ k}.Finite) (h₂ : ∀ k, {z | φ (i₂ (cls₂ z)) ≤ k}.Finite)
    {e : L → Fin 3 → (x : M) → TangentSpace I x} (he : ∀ n, IsLocalFrameOn I E ∞ (e n) univ)
    (u : L → G → (x : M) → TangentSpace I x)
    (η : L → (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) {J : G → ℤ}
    (hcount : ∀ h, ∀ᶠ n in l, IsMonopoleCount (he n) (u n h) (η n) (J h))
    (hglue : ∀ h, ∀ᶠ n in l,
      ∃ r : {p : Z₁ × Z₂ // s + (i₁ (cls₁ p.1) + i₂ (cls₂ p.2)) = h} → Configuration (he n),
        (∀ p, IsMonopole (he n) (u n h) (η n) (r p)) ∧
        (∀ d, IsMonopole (he n) (u n h) (η n) d → ∃! p, GaugeEquivalent (he n) (u n h) d (r p)) ∧
        ∀ p, monopoleSign (he n) (u n h) (r p) = c * (σ₁ p.1.1 * σ₂ p.1.2)) :
    J = seriesAction (single s c)
      (mapSeries (i₁.coprod i₂) (prodSeries (mapSeries cls₁ σ₁) (mapSeries cls₂ σ₂))) := by
  funext h
  obtain ⟨n, hn, r, hr, hu, hsign⟩ := ((hcount h).and (hglue h)).exists
  have : Finite {p : Z₁ × Z₂ // s + (i₁ (cls₁ p.1) + i₂ (cls₂ p.2)) = h} :=
    (Gluing.finite_splittings h₁ h₂ s h).to_subtype
  rw [Gluing.seriesAction_product_apply h₁ h₂ σ₁ σ₂ s h c, hn.eq_finsum r hr hu]
  exact finsum_congr hsign

end Count

end SeibergWitten
