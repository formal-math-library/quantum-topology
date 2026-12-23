/-
Unions of two manifolds along a part of their boundaries.
-/
import Canon.Lemmas.StatementNotions.PLCollar.Germs

/-!
# Unions along a part of the boundary

Two piecewise-linear manifolds that meet in a part of their boundaries form a manifold near the
common points.

## Main results

* `PLTopology.isLocallyCube_union`: points in the interior of the common part are interior points.
* `PLTopology.isLocallyCube_union_corner`: points in the boundary of the common part are boundary
  points.
-/

open Set Filter Topology PLBlob

namespace PLTopology

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {k : ℕ}

/-- Linear isomorphisms are isomorphisms of germs. -/
theorem isGermIso_linear {f : V → W} {g : W → V} (hf : IsLinearMap ℝ f) (hg : IsLinearMap ℝ g)
    (hgf : ∀ z, g (f z) = z) (hfg : ∀ w, f (g w) = w) {P : Set V} {x : V} {Q : Set W} (hx : x ∈ P)
    (h : ∀ z, f z ∈ Q ↔ z ∈ P) : IsGermIso f g P x Q (f x) :=
  .of_affine hx rfl ⟨univ, univ_mem, isPLOn_of_isLinearMap hf _⟩
    ⟨univ, univ_mem, isPLOn_of_isLinearMap hg _⟩
    (.of_forall fun z hz => ⟨(h z).2 hz, hgf z⟩)
    (.of_forall fun w hw => ⟨(h _).1 ((hfg w).symm ▸ hw), hfg w⟩)

/-- A half plane is a quadrant. -/
theorem isGermIso_quadrant : IsGermIso
    (fun p : ℝ × ℝ => (p.2 + max p.1 0, p.2 + max (-p.1) 0)) (fun q => (q.1 - q.2, min q.1 q.2))
    (univ ×ˢ Ici 0) (0, 0) (Ici 0 ×ˢ Ici 0) (0, 0) := by
  have h1 : IsPLOn (Prod.fst : ℝ × ℝ → ℝ) univ :=
    isPLOn_of_isLinearMap (LinearMap.fst ℝ ℝ ℝ).isLinear _
  have h2 : IsPLOn (Prod.snd : ℝ × ℝ → ℝ) univ :=
    isPLOn_of_isLinearMap (LinearMap.snd ℝ ℝ ℝ).isLinear _
  have h3 : IsPLOn (fun p : ℝ × ℝ => -p.1) univ :=
    isPLOn_of_isLinearMap (-LinearMap.fst ℝ ℝ ℝ).isLinear _
  have h0 : IsPLOn (fun _ : ℝ × ℝ => (0 : ℝ)) univ :=
    isPLOn_of_isLinearMap (0 : ℝ × ℝ →ₗ[ℝ] ℝ).isLinear _
  refine .of_affine ⟨trivial, self_mem_Ici⟩ (by simp) ⟨univ, univ_mem,
    (h2.add (h1.max h0)).prodMk (h2.add (h3.max h0))⟩
    ⟨univ, univ_mem, (h1.sub h2).prodMk (h1.min h2)⟩
    (.of_forall fun p hp => ?_) (.of_forall fun q hq => ?_)
  · have h : 0 ≤ p.2 := hp.2
    refine ⟨⟨add_nonneg h (le_max_right _ _), add_nonneg h (le_max_right _ _)⟩, ?_⟩
    rcases le_total p.1 0 with h' | h'
    · ext <;> simp [h']
    · ext <;> simp [h']
  · have h : 0 ≤ q.1 ∧ 0 ≤ q.2 := hq
    refine ⟨⟨trivial, le_min h.1 h.2⟩, ?_⟩
    rcases le_total q.1 q.2 with h' | h'
    · ext <;> simp [h']
    · ext <;> simp [h']

omit [FiniteDimensional ℝ V] in
/-- The boundary has no boundary. -/
theorem exists_sameGerm_boundarySet {P : Set V} {x : V} (h : IsLocallyCube (k + 1) P x)
    (hx : x ∈ boundarySet (k + 1) P) :
    ∃ y, SameGerm (boundarySet (k + 1) P) x (univ : Set (Fin k → ℝ)) y := by
  obtain ⟨y, f, g, hf⟩ := exists_sameGerm_orthant h (boundarySet_subset P hx)
  have hb := hf.boundary hx
  exact ⟨_, .trans ⟨f, g, hb⟩ (sameGerm_iff.2 ⟨_, subset_rfl, _, subset_rfl, self_mem_nhdsWithin,
    self_mem_nhdsWithin, boundaryOrthantHomeo k, hb.mem_right, rfl⟩)⟩

/-- The reflection of a half line. -/
theorem isGermIso_neg {Z : Set V} {x : V} (hx : x ∈ Z) : IsGermIso
    (fun p : V × ℝ => (p.1, -p.2)) (fun p => (p.1, -p.2)) (Z ×ˢ Ici 0) (x, 0) (Z ×ˢ Iic 0)
      (x, 0) := by
  have h : IsLinearMap ℝ fun p : V × ℝ => (p.1, -p.2) :=
    ⟨fun p q => by ext <;> simp [add_comm], fun c p => by ext <;> simp⟩
  have hx' : (x, (0 : ℝ)) ∈ Z ×ˢ Ici (0 : ℝ) := ⟨hx, self_mem_Ici⟩
  simpa using isGermIso_linear (Q := Z ×ˢ Iic 0) h h (fun _ => by simp) (fun _ => by simp) hx'
    fun z => by simp

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- Local sections of an isomorphism of germs are its inverse. -/
theorem IsGermIso.eventually_eq {f : V → W} {g : W → V} {P : Set V} {x : V} {Q : Set W} {y : W}
    (h : IsGermIso f g P x Q y) {C : Set V} {C' : Set W} {s : W → V} (hC : C ⊆ P)
    (hs : Tendsto s (𝓝[C'] y) (𝓝[C] x)) (hfs : ∀ᶠ w in 𝓝[C'] y, f (s w) = w) :
    ∀ᶠ w in 𝓝[C'] y, g w = s w := by
  filter_upwards [hfs, hs.eventually (nhdsWithin_mono x hC h.left_inv)] with w h1 h2
  rw [← h2.2, h1]

open Classical in
/-- Two collars of the same set `Z` form a product with a line. -/
theorem exists_collar_union {A B Z : Set V} {x : V} {f f' : V → V × ℝ} {g g' : V × ℝ → V}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∩ B = Z)
    (hf : IsGermIso f g A x (Z ×ˢ Ici (0 : ℝ)) (x, 0)) (hf0 : ∀ᶠ z in 𝓝[Z] x, f z = (z, 0))
    (hf' : IsGermIso f' g' B x (Z ×ˢ Ici (0 : ℝ)) (x, 0)) (hf'0 : ∀ᶠ z in 𝓝[Z] x, f' z = (z, 0)) :
    ∃ F G, IsGermIso F G (A ∪ B) x (Z ×ˢ (univ : Set ℝ)) (x, 0) ∧ EqOn F f A := by
  have hZ : IsClosed Z := hAB ▸ hA.inter hB
  have hn := hf'.trans (isGermIso_neg (hAB ▸ ⟨hf.mem, hf'.mem⟩))
  have hs : Tendsto Prod.fst (𝓝[Z ×ˢ Ici (0 : ℝ) ∩ Z ×ˢ Iic 0] (x, (0 : ℝ))) (𝓝[Z] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨continuous_fst.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw using hw.1.1
  have := hf.union hA hB (hZ.prod isClosed_Ici) (hZ.prod isClosed_Iic) hn
    (by rw [hAB]; filter_upwards [hf0, hf'0] with z h1 h2; simp [h1, h2]) (by
      filter_upwards [hf.eventually_eq (hAB ▸ inter_subset_left) hs (by
          filter_upwards [hs.eventually hf0, self_mem_nhdsWithin] with w h1 h2
          exact h1.trans (Prod.ext rfl (le_antisymm h2.1.2 h2.2.2))),
        hn.eventually_eq (hAB ▸ inter_subset_right) hs (by
          filter_upwards [hs.eventually hf'0, self_mem_nhdsWithin] with w h1 h2
          rw [Function.comp_apply, h1]
          exact Prod.ext rfl (le_antisymm (neg_zero.trans_le h2.1.2) (h2.2.2.trans neg_zero.ge)))]
        with w h1 h2
      rw [h1, h2])
  rw [← prod_union, union_comm (Ici _), Iic_union_Ici] at this
  exact ⟨_, _, this, fun z hz => piecewise_eq_of_mem _ _ _ hz⟩

omit [FiniteDimensional ℝ V] in
/-- A collar germ when the boundary is known near the point. -/
theorem exists_collar_germ_of_eventually {A Y : Set V} {x : V} (h : IsLocallyCube (k + 1) A x)
    (hx : x ∈ Y) (hY : ∀ᶠ z in 𝓝 x, z ∈ boundarySet (k + 1) A ↔ z ∈ Y) :
    ∃ f g, IsGermIso f g A x (Y ×ˢ Ici (0 : ℝ)) (x, 0) ∧ ∀ᶠ z in 𝓝[Y] x, f z = (z, 0) := by
  obtain ⟨f, g, hf, hf0⟩ := exists_collar_germ h (hY.self_of_nhds.2 hx)
  refine ⟨f, g, hf.congr_set (.of_forall fun _ => Iff.rfl) ?_, ?_⟩
  · rw [nhds_prod_eq]
    filter_upwards [hY.prod_inl (𝓝 (0 : ℝ))] with p hp
    exact and_congr hp.symm Iff.rfl
  · rwa [← nhdsWithin_eq_iff_eventuallyEq.2 (eventuallyEq_set.2 hY)]

/-- Two manifolds glued along their boundaries near `x`. -/
theorem sameGerm_union {A B : Set V} {x : V} (hA : IsClosed A) (hB : IsClosed B) (hx : x ∈ A ∩ B)
    (h : IsLocallyCube (k + 1) A x) (h' : IsLocallyCube (k + 1) B x)
    (hY : ∀ᶠ z in 𝓝 x, z ∈ boundarySet (k + 1) A ↔ z ∈ A ∩ B)
    (hY' : ∀ᶠ z in 𝓝 x, z ∈ boundarySet (k + 1) B ↔ z ∈ A ∩ B) :
    SameGerm (A ∪ B) x ((A ∩ B) ×ˢ (univ : Set ℝ)) (x, 0) := by
  obtain ⟨f, g, hf, hf0⟩ := exists_collar_germ_of_eventually h hx hY
  obtain ⟨f', g', hf', hf'0⟩ := exists_collar_germ_of_eventually h' hx hY'
  obtain ⟨F, G, hF, -⟩ := exists_collar_union hA hB rfl hf hf0 hf' hf'0
  exact ⟨F, G, hF⟩

/-- The product of a product. -/
theorem isGermIso_assoc {Z : Set V} {x : V} {s t : Set ℝ} (hx : x ∈ Z) (hs : 0 ∈ s) (ht : 0 ∈ t) :
    IsGermIso (fun p : (V × ℝ) × ℝ => (p.1.1, (p.1.2, p.2))) (fun p => ((p.1, p.2.1), p.2.2))
      ((Z ×ˢ s) ×ˢ t) ((x, 0), 0) (Z ×ˢ (s ×ˢ t)) (x, (0, 0)) :=
  isGermIso_linear ⟨fun _ _ => rfl, fun _ _ => rfl⟩ ⟨fun _ _ => rfl, fun _ _ => rfl⟩ (fun _ => rfl)
    (fun _ => rfl) (⟨⟨hx, hs⟩, ht⟩ : ((x, (0 : ℝ)), (0 : ℝ)) ∈ (Z ×ˢ s) ×ˢ t)
    fun _ => and_assoc.symm

/-- A manifold `A` whose boundary is the union of `Y` and `R` is, near a point of the common
boundary `Z` of `Y` and `R`, the product of `Z` and a quadrant, in which `Y` is one side. -/
theorem exists_quadrant_germ {A Y R Z : Set V} {x : V} (hA : IsLocallyCube (k + 2) A x)
    (hY : IsClosed Y) (hR : IsClosed R) (hRx : IsLocallyCube (k + 1) R x)
    (hAYR : ∀ᶠ z in 𝓝 x, z ∈ boundarySet (k + 2) A ↔ z ∈ Y ∪ R)
    (hRZ : ∀ᶠ z in 𝓝 x, z ∈ boundarySet (k + 1) R ↔ z ∈ Z) (hYR : Y ∩ R = Z) (hx : x ∈ Z)
    {φ : V → V × ℝ} {ψ : V × ℝ → V} (hφ : IsGermIso φ ψ Y x (Z ×ˢ Ici (0 : ℝ)) (x, 0))
    (hφ0 : ∀ᶠ z in 𝓝[Z] x, φ z = (z, 0)) :
    ∃ f g, IsGermIso f g A x (Z ×ˢ (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ))) (x, (0, 0)) ∧
      ∀ᶠ y in 𝓝[Y] x, f y = ((φ y).1, ((φ y).2, 0)) := by
  obtain ⟨φ', ψ', hφ', hφ'0⟩ := exists_collar_germ_of_eventually hRx hx hRZ
  obtain ⟨F, G, hF, hFφ⟩ := exists_collar_union hY hR hYR hφ hφ0 hφ' hφ'0
  obtain ⟨c, c', hc, hc0⟩ := exists_collar_germ_of_eventually hA (.inl hφ.mem) hAYR
  have := hc.trans ((hF.prodMap (IsGermIso.refl (P := Ici (0 : ℝ)) self_mem_Ici)).trans
    ((isGermIso_assoc hx (mem_univ _) self_mem_Ici).trans ((IsGermIso.refl hx).prodMap
      isGermIso_quadrant)))
  refine ⟨_, _, this, ?_⟩
  filter_upwards [nhdsWithin_mono x subset_union_left hc0, hφ.left_inv, self_mem_nhdsWithin]
    with y h1 h2 h3
  have h4 : 0 ≤ (φ y).2 := h2.1.2
  simp [h1, hFφ h3, h4]

open Classical in
/-- Two manifolds glued along a part `Y` of their boundaries, near a boundary point of `Y`. -/
theorem sameGerm_union_corner {A B R R' Z : Set V} {x : V} (hA : IsClosed A) (hB : IsClosed B)
    (hR : IsClosed R) (hR' : IsClosed R') (hAx : IsLocallyCube (k + 2) A x)
    (hBx : IsLocallyCube (k + 2) B x) (hYx : IsLocallyCube (k + 1) (A ∩ B) x)
    (hRx : IsLocallyCube (k + 1) R x) (hR'x : IsLocallyCube (k + 1) R' x)
    (hAR : ∀ᶠ z in 𝓝 x, z ∈ boundarySet (k + 2) A ↔ z ∈ A ∩ B ∪ R)
    (hBR : ∀ᶠ z in 𝓝 x, z ∈ boundarySet (k + 2) B ↔ z ∈ A ∩ B ∪ R')
    (hYZ : ∀ᶠ z in 𝓝 x, z ∈ boundarySet (k + 1) (A ∩ B) ↔ z ∈ Z)
    (hRZ : ∀ᶠ z in 𝓝 x, z ∈ boundarySet (k + 1) R ↔ z ∈ Z)
    (hR'Z : ∀ᶠ z in 𝓝 x, z ∈ boundarySet (k + 1) R' ↔ z ∈ Z) (hZ : A ∩ B ∩ R = Z)
    (hZ' : A ∩ B ∩ R' = Z) (hx : x ∈ Z) :
    SameGerm (A ∪ B) x (Z ×ˢ (Ici (0 : ℝ) ×ˢ (univ : Set ℝ))) (x, (0, 0)) := by
  have hY : IsClosed (A ∩ B) := hA.inter hB
  have hZc : IsClosed Z := hZ ▸ hY.inter hR
  obtain ⟨φ, ψ, hφ, hφ0⟩ := exists_collar_germ_of_eventually hYx hx hYZ
  obtain ⟨f, g, hf, hf0⟩ := exists_quadrant_germ hAx hY hR hRx hAR hRZ hZ hx hφ hφ0
  obtain ⟨f', g', hf', hf'0⟩ := exists_quadrant_germ hBx hY hR' hR'x hBR hR'Z hZ' hx hφ hφ0
  have hl : IsLinearMap ℝ fun p : V × (ℝ × ℝ) => (p.1, (p.2.1, -p.2.2)) :=
    ⟨fun p q => by ext <;> simp [add_comm], fun c p => by ext <;> simp⟩
  have hn := hf'.trans (y := (x, (0, 0))) (z := (x, (0, -0)))
    (isGermIso_linear (Q := Z ×ˢ (Ici 0 ×ˢ Iic 0)) hl hl (fun _ => by simp) (fun _ => by simp)
      hf'.mem_right fun _ => and_congr_right fun _ => and_congr_right fun _ => neg_nonpos)
  rw [neg_zero] at hn
  have hp : Tendsto (fun w : V × (ℝ × ℝ) => (w.1, w.2.1))
      (𝓝[Z ×ˢ (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) ∩ Z ×ˢ (Ici (0 : ℝ) ×ˢ Iic (0 : ℝ))] (x, (0, 0)))
      (𝓝[Z ×ˢ Ici (0 : ℝ)] (x, 0)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun w : V × (ℝ × ℝ) => (w.1, w.2.1) := by fun_prop
      exact (this.tendsto (x, (0, 0))).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw using ⟨hw.1.1, hw.1.2.1⟩
  have hs := hφ.symm.tendsto.comp hp
  have := hf.union hA hB (hZc.prod (isClosed_Ici.prod isClosed_Ici))
    (hZc.prod (isClosed_Ici.prod isClosed_Iic)) hn
    (by filter_upwards [hf0, hf'0] with z h1 h2; simp [h1, h2]) (by
      filter_upwards [hf.eventually_eq inter_subset_left hs (by
          filter_upwards [hs.eventually hf0, hp.eventually hφ.right_inv, self_mem_nhdsWithin]
            with w h1 h2 h3
          have h4 : w.2.2 = 0 := le_antisymm h3.2.2.2 h3.1.2.2
          rw [h1, Function.comp_apply, h2.2, ← h4]),
        hn.eventually_eq inter_subset_right hs (by
          filter_upwards [hs.eventually hf'0, hp.eventually hφ.right_inv, self_mem_nhdsWithin]
            with w h1 h2 h3
          have h4 : w.2.2 = 0 := le_antisymm h3.2.2.2 h3.1.2.2
          rw [Function.comp_apply, h1, Function.comp_apply, h2.2, neg_zero, ← h4])]
        with w h1 h2
      rw [h1, h2])
  rw [← prod_union, ← prod_union, union_comm (Ici _) (Iic _), Iic_union_Ici] at this
  exact ⟨_, _, this⟩

end PLTopology
