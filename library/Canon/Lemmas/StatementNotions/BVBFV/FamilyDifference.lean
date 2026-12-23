/-
The weights of a graph for two propagators with a width.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.RegularisedFamilies
import Canon.Lemmas.StatementNotions.BVBFV.ConnectedGraphs

/-!
# Two families of propagators

Let two propagators with a width have seam families in the same coordinates near every
configuration, such that their difference has one that sees no pair.  Then the weights of a graph
without fields, in which one vertex lies in every closed cluster, differ at small widths by
something tending to the difference of the weights at width zero: replacing one propagator after
the other, every step has a product with one pair less, hence with few loops.

## Main results

* `StatementNotions.BVBFV.tendsto_configurationIntegral_of_ends`: the limit for a list of factors.
* `StatementNotions.BVBFV.tendsto_graphWeight_sub`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

open _root_.BVBFV QuantisationTheory.BVBFV QuantisationTheory.BVBFV.ClusterLimit
open QuantisationTheory.BVBFV.SeamRegularisation

section Lists

variable {n k m N : ℕ} {P : PolarisedManifold (n + 1)} {G : GaugeData (n + 1) P.M P.N}

/-- **The product is additive in a factor at a pair.** -/
theorem seamIntegrand_pair_eq_add (pre post : List (SeamFactor P k m)) (p p' : Fin k ⊕ Fin m)
    {q : ℕ} (f g : ℝ → P.PairForm q) (h : ℝ) (x : Fin k → P.M) (y : Fin m → P.N)
    (w : Fin (k * (n + 1 + 1) + m * (n + 1)) → ConfigurationVector (n + 1) k m) :
    seamIntegrand G (pre ++ SeamFactor.pair p p' q f :: post) h x y w =
      seamIntegrand G (pre ++ SeamFactor.pair p p' q g :: post) h x y w +
        seamIntegrand G (pre ++ SeamFactor.pair p p' q (fun h => f h - g h) :: post) h x y w := by
  simp only [seamIntegrand, List.map_append, List.map_cons]
  refine Eq.trans ?_ (wedgeValue_add _ _ _ _ w)
  refine congrArg (fun a => wedgeValue (_ ++ (⟨q, a⟩ : HomForm _) :: _) w) ?_
  refine ContinuousAlternatingMap.ext fun v => ?_
  exact (add_sub_cancel _ _).symm

/-- Sums of absolutely integrable forms are absolutely integrable. -/
theorem isConfigurationIntegrable_add {F F' : (Fin k → P.M) → (Fin m → P.N) →
      (Fin (k * (n + 1 + 1) + m * (n + 1)) → ConfigurationVector (n + 1) k m) → ℂ}
    (hF : IsConfigurationIntegrable P.orientation P.boundaryOrientation F)
    (hF' : IsConfigurationIntegrable P.orientation P.boundaryOrientation F') :
    IsConfigurationIntegrable P.orientation P.boundaryOrientation
      fun x y w => F x y w + F' x y w := by
  simpa using (configurationIntegral_finsetSum (oM := P.orientation) (oN := P.boundaryOrientation)
    (Finset.univ : Finset Bool) (fun b => cond b F F') fun b _ => by cases b <;> assumption).1

/-- Products of factors that are regular at a width are absolutely integrable there. -/
theorem isConfigurationIntegrable_seamIntegrand (hincl : G.incl = P.incl) {η : P.PairForm (n + 1)}
    (hη : IsSmoothOnTwoPoints P η) {L : List (SeamFactor P k m)} {h : ℝ}
    (hL : ∀ j ∈ L, (j.atWidth h).IsRegular) (ς : ℂ) :
    IsConfigurationIntegrable P.orientation P.boundaryOrientation
      fun x y w => ς * (seamIntegrand G L h x y w : ℂ) := by
  have heq : (fun x y w => ς * (seamIntegrand G L h x y w : ℂ)) = fun x y w =>
      ς * (wedgeValue ((L.map (SeamFactor.atWidth h)).map fun j =>
        (⟨j.degree, j.value (G.withForms η G.chi G.chiDual) x y⟩ :
          HomForm (ConfigurationVector (n + 1) k m))) w : ℂ) := by
    funext x y w
    rw [seamIntegrand, List.map_map]
    refine congrArg (fun S => ς * (wedgeValue S w : ℂ)) (List.map_congr_left fun j _ => ?_)
    cases j <;> rfl
  rw [heq]
  exact isConfigurationIntegrable_regular (G := G.withForms η G.chi G.chiDual) hincl hη
    (L.map (SeamFactor.atWidth h)) (by simpa using hL) ς

/-- Factors which eventually are their values at width zero have such a product. -/
theorem exists_eventually_seamIntegrand_eq_zero {L : List (SeamFactor P k m)}
    {p : (Fin k → P.M) × (Fin m → P.N)}
    (hL : ∀ j ∈ L, ∃ O ∈ 𝓝 p, ∀ᶠ h in 𝓝[>] 0, ∀ q ∈ O,
      (⟨(j.atWidth h).degree, (j.atWidth h).value G q.1 q.2⟩ :
        HomForm (ConfigurationVector (n + 1) k m)) =
          ⟨(j.atWidth 0).degree, (j.atWidth 0).value G q.1 q.2⟩) :
    ∃ O ∈ 𝓝 p, ∀ᶠ h in 𝓝[>] 0, ∀ q ∈ O,
      seamIntegrand G L h q.1 q.2 = seamIntegrand G L 0 q.1 q.2 := by
  suffices h : ∃ O ∈ 𝓝 p, ∀ᶠ h in 𝓝[>] 0, ∀ q ∈ O, L.map (fun j =>
      (⟨(j.atWidth h).degree, (j.atWidth h).value G q.1 q.2⟩ :
        HomForm (ConfigurationVector (n + 1) k m))) =
          L.map fun j => ⟨(j.atWidth 0).degree, (j.atWidth 0).value G q.1 q.2⟩ by
    obtain ⟨O, hO, h⟩ := h
    exact ⟨O, hO, h.mono fun h hh q hq => funext fun w =>
      congrArg (fun S => wedgeValue S w) (hh q hq)⟩
  induction L with
  | nil => exact ⟨univ, univ_mem, Eventually.of_forall fun _ _ _ => rfl⟩
  | cons j L ih =>
    obtain ⟨O, hO, h⟩ := hL j List.mem_cons_self
    obtain ⟨O', hO', h'⟩ := ih fun i hi => hL i (List.mem_cons_of_mem _ hi)
    refine ⟨O ∩ O', inter_mem hO hO', (h.and h').mono fun h hh q hq => ?_⟩
    exact congrArg₂ List.cons (hh.1 q hq.1) (hh.2 q hq.2)

variable {seam W : Set P.M} {t : P.M → ℝ} {A : AngularForm.Data (𝓡∂ (n + 2)) P.M N}
  {es : P.M → ClusterLimit.Coord N} {ν : ClusterLimit.Coord N}

/-- Off the seam a factor at a pair eventually is its value at width zero if its form is. -/
theorem exists_eventually_pair_eq_zero (hW : IsSeamHeight P seam W t) (hincl : G.incl = P.incl)
    {q : ℕ} {f : ℝ → P.PairForm q} (hf : ∀ p : P.M × P.M, p.1 ∉ seam → p.2 ∉ seam →
      ∃ O ∈ 𝓝 p, ∀ᶠ h in 𝓝[>] 0, ∀ q ∈ O, f h q = f 0 q) {x : Fin k → P.M}
    (hx : ∀ v, x v ∉ seam) (y : Fin m → P.N) (p p' : Fin k ⊕ Fin m) :
    ∃ O ∈ 𝓝 (x, y), ∀ᶠ h in 𝓝[>] 0, ∀ z ∈ O,
      (⟨((SeamFactor.pair p p' q f).atWidth h).degree,
        ((SeamFactor.pair p p' q f).atWidth h).value G z.1 z.2⟩ :
          HomForm (ConfigurationVector (n + 1) k m)) =
        ⟨((SeamFactor.pair p p' q f).atWidth 0).degree,
          ((SeamFactor.pair p p' q f).atWidth 0).value G z.1 z.2⟩ := by
  let Φ : Fin k ⊕ Fin m → (Fin k → P.M) × (Fin m → P.N) → P.M :=
    fun i z => configurationPoint G.incl z.1 z.2 i
  have hΦ : ∀ i, Continuous (Φ i) := by
    rintro (v | b)
    · exact (continuous_apply v).comp continuous_fst
    · exact (hincl.symm ▸ P.smooth_incl.continuous : Continuous G.incl).comp
        ((continuous_apply b).comp continuous_snd)
  have hnot : ∀ i, Φ i (x, y) ∉ seam := by
    rintro (v | b) hm
    · exact hx v hm
    · have h1 : G.incl (y b) ∈ range P.incl := ⟨y b, by rw [hincl]⟩
      rw [P.isBoundary.2.2.1] at h1
      exact (((𝓡∂ (n + 2)).isBoundaryPoint_iff_not_isInteriorPoint _).1 h1)
        (hW.isInteriorPoint _ (hW.subset hm))
  obtain ⟨O, hO, heq⟩ := hf (Φ p (x, y), Φ p' (x, y)) (hnot _) (hnot _)
  refine ⟨_, ((hΦ p).prodMk (hΦ p')).continuousAt.preimage_mem_nhds hO,
    heq.mono fun h hh z hz => congrArg (Sigma.mk q) ?_⟩
  have hz' : f h (Φ p z, Φ p' z) = f 0 (Φ p z, Φ p' z) := hh _ hz
  simp only [PointFactor.value, SeamFactor.atWidth, Φ] at hz' ⊢
  rw [hz']

/-- **The limit of configuration integrals** for a list of factors with ends. -/
theorem tendsto_configurationIntegral_of_ends (hW : IsSeamHeight P seam W t)
    (hfr : IsSeamFrame A es t ν W) (heW : ∀ x ∈ W, A.e x = es x + t x • ν)
    (hincl : G.incl = P.incl) (L : List (SeamFactor P k m × Fin k × Fin k)) (ς : ℂ)
    (hloops : ∀ β : Finset (Fin k), β.Nonempty → HasLowLoops L Prod.snd n β)
    (hint : ∀ᶠ h in 𝓝[>] 0, IsConfigurationIntegrable P.orientation P.boundaryOrientation
      fun x y w => (seamIntegrand G (L.map Prod.fst) h x y w : ℂ))
    (hoff : ∀ x y, (∀ v, x v ∉ seam) → ∃ O ∈ 𝓝 (x, y), ∀ᶠ h in 𝓝[>] 0, ∀ p ∈ O,
      seamIntegrand G (L.map Prod.fst) h p.1 p.2 = seamIntegrand G (L.map Prod.fst) 0 p.1 p.2)
    (hfam : ∀ c e u₀, (∀ v, u₀.1 v ∈ (extChartAt (𝓡∂ (n + 2)) (c v)).target) →
      (∀ b, u₀.2 b ∈ (extChartAt (𝓡 (n + 1)) (e b)).target) →
      ∃ s : Set (ConfigurationVector (n + 1) k m), IsCompact s ∧ u₀ ∈ s ∧
      s ∈ 𝓝[{u | ∀ v, u.1 v ∈ range (𝓡∂ (n + 2))}] u₀ ∧ ∃ K : SeamCentring P seam W t c e s,
      ∀ q ∈ L, K.HasSeamFamily es ν q.1 q.2) :
    IsConfigurationIntegrable P.orientation P.boundaryOrientation
        (fun x y w => ς * (seamIntegrand G (L.map Prod.fst) 0 x y w : ℂ)) ∧
      Tendsto (fun h => configurationIntegral P.orientation P.boundaryOrientation
          fun x y w => ς * (seamIntegrand G (L.map Prod.fst) h x y w : ℂ)) (𝓝[>] 0)
        (𝓝 (configurationIntegral P.orientation P.boundaryOrientation
          fun x y w => ς * (seamIntegrand G (L.map Prod.fst) 0 x y w : ℂ))) := by
  let g : Fin (L.map Prod.fst).length → SeamFactor P k m × Fin k × Fin k :=
    fun i => L.get (i.cast (List.length_map _))
  have hg : (List.finRange (L.map Prod.fst).length).map g = L :=
    List.ext_getElem (by simp) (by simp [g])
  refine tendsto_configurationIntegral_of_seamFamilies hW hfr heW G hincl (L.map Prod.fst)
    (fun i => (g i).2) ς (fun β hβ => ?_) hint hoff ?_ fun c e u₀ hb he => ?_
  · have h := hloops β hβ
    rw [← hg] at h
    simp only [HasLowLoops, List.countP_map] at h
    exact h
  · intro x y _ _ _ _
    have key : ∀ S : List (HomForm (ConfigurationVector (n + 1) k m)),
        ∃ a : ConfigurationVector (n + 1) k m [⋀^Fin (k * (n + 1 + 1) + m * (n + 1))]→ₗ[ℝ] ℂ,
          ∀ w, (wedgeValue S w : ℂ) = a w := by
      intro S
      by_cases h : degreeSum S = k * (n + 1 + 1) + m * (n + 1)
      · first
          | refine ⟨AlternatingMap.domDomCongr (finCongr h)
              (Complex.ofRealCLM.toLinearMap.compAlternatingMap
                (wedgeList S).toAlternatingMap), fun w => ?_⟩
          | refine ⟨AlternatingMap.domDomCongr (finCongr h)
              (Complex.ofRealCLM.toLinearMap.compAlternatingMap (wedgeList S)), fun w => ?_⟩
        unfold wedgeValue
        rw [dif_pos h]
        rfl
      · refine ⟨0, fun w => ?_⟩
        unfold wedgeValue
        rw [dif_neg h]
        exact Complex.ofReal_zero
    simp only [seamIntegrand]
    exact key _
  · obtain ⟨s, hs, hu₀, hsA, K, hK⟩ := hfam c e u₀ hb he
    refine ⟨s, hs, hu₀, hsA, K, fun i => ?_⟩
    have h1 : (L.map Prod.fst)[i] = (g i).1 := by simp [g]
    rw [h1]
    exact hK _ (List.get_mem _ _)

end Lists

section Loops

variable {n k : ℕ} {P : PolarisedManifold (n + 1)} {ι : Type} {V : Interaction (n + 1) P.M ι}
  {G : GaugeData (n + 1) P.M P.N} {τ : Fin k → V.Monomial} {l : List (G.variables ι).Point}
  {Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}

/-- **Trivalent monomials: at most three edges inside a set for two of its points.** -/
theorem two_mul_card_innerHeads_le (hΓ : IsGraph V G τ l Γ) (harity : ∀ t, V.arity t = 3)
    (β : Finset (Fin k)) : 2 * (innerHeads Γ β).card ≤ 3 * β.card := by
  classical
  let H : Finset (HalfEdge V G τ l) := Finset.univ.filter fun g => g.vertex ∈ β.disjSum ∅
  have hH : H.card = 3 * β.card := by
    have : H = ((β.sigma fun v => (Finset.univ : Finset (Fin (V.arity (τ v))))).map
        ⟨Sum.inl, Sum.inl_injective⟩ : Finset (HalfEdge V G τ l)) := by
      ext g
      rcases g with g | g <;> simp [H, HalfEdge.vertex]
    rw [this, Finset.card_map, Finset.card_sigma]
    simp [harity, mul_comm]
  have h1 : (innerHeads Γ β).card ≤ (H.filter fun g => g.field.isLeft = true).card :=
    Finset.card_le_card fun g hg => by
      obtain ⟨-, hl, g', -, hm, -⟩ := Finset.mem_filter.1 hg
      exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hm⟩, hl⟩
  have h2 : (innerHeads Γ β).card ≤ (H.filter fun g => ¬ g.field.isLeft = true).card := by
    choose! f hf using fun g (hg : g ∈ innerHeads Γ β) => (Finset.mem_filter.1 hg).2.2
    refine Finset.card_le_card_of_injOn f (fun g hg => ?_) fun a ha b hb h => ?_
    · have h3 := isRight_field_of_edge hΓ (hf g hg).1 (Finset.mem_filter.1 hg).2.1
      exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, (hf g hg).2.2⟩, by
        rcases hq : (f g).field with i | i <;> simp_all⟩
    · exact Sum.inl_injective ((hΓ.1 _ _ (hf a ha).1).1.symm.trans
        (h ▸ (hΓ.1 _ _ (hf b hb).1).1))
  have h3 := Finset.card_filter_add_card_filter_not (s := H) fun g => g.field.isLeft = true
  omega

/-- The ends of a slot are those of the graph. -/
theorem seamEnds_slotSeamFactor (D E : GaugeWidth G) (v₀ : Fin k) (s : GraphSlot V G τ l) :
    seamEnds v₀ (slotSeamFactor D Γ s) = seamEnds v₀ (slotSeamFactor E Γ s) := by
  rcases s with (v | b) | g
  · rfl
  · rfl
  · simp only [slotSeamFactor]
    rcases Γ g with g' | a
    · rcases g with g | g <;> rcases g' with g' | g' <;> rfl
    · rfl

end Loops

section Families

variable {n N : ℕ} {P : PolarisedManifold (n + 1)} {seam W : Set P.M} {t : P.M → ℝ}

variable {ι : Type} {V : Interaction (n + 1) P.M ι} {G : GaugeData (n + 1) P.M P.N}
  {A : AngularForm.Data (𝓡∂ (n + 2)) P.M N} {es : P.M → ClusterLimit.Coord N}
  {ν : ClusterLimit.Coord N} {k : ℕ} {τ : Fin k → V.Monomial}
  {Γ : HalfEdge V G τ ([] : List (G.variables ι).Point) →
    HalfEdge V G τ ([] : List (G.variables ι).Point) ⊕ Fin 0}

/-- A closed cluster of a graph without fields and with the first vertex in every closed cluster
is everything. -/
theorem eq_univ_of_isClosedCluster (hΓ : IsGraph V G τ [] Γ) (hroot : IsRootedGraph k τ [] Γ)
    {β : Finset (Fin k)} (hβ : β.Nonempty) (hcl : IsClosedCluster Γ β) : β = Finset.univ := by
  classical
  by_contra hne
  have hcl' : IsClosedCluster Γ βᶜ := fun g hg => by
    rcases hg' : Γ g with g' | a
    · refine ⟨g', rfl, ?_⟩
      rcases g with g | g
      · rcases g' with g' | g'
        · refine Finset.inl_mem_disjSum.2 (Finset.mem_compl.2 fun h => ?_)
          obtain ⟨u, hu, hmem⟩ := hcl (Sum.inl g') (Finset.inl_mem_disjSum.2 h)
          rw [(hΓ.1 _ _ hg').1, Sum.inl.injEq] at hu
          subst hu
          exact Finset.mem_compl.1 (Finset.inl_mem_disjSum.1 hg) (Finset.inl_mem_disjSum.1 hmem)
        · exact g'.1.elim0
      · exact g.1.elim0
    · exact a.elim0
  obtain ⟨v, hv, hv0⟩ := hroot β hβ hcl
  obtain ⟨v', hv', hv0'⟩ := hroot βᶜ
    (Finset.nonempty_iff_ne_empty.2 fun h => hne (Finset.compl_eq_empty_iff β |>.1 h)) hcl'
  exact Finset.mem_compl.1 hv' (Fin.ext (hv0'.trans hv0.symm) ▸ hv)

/-- The factors of a graph without fields are the coefficients and the propagators. -/
theorem slotSeamFactor_nil (hΓ : IsGraph V G τ [] Γ) (D : GaugeWidth G)
    {Q : SeamFactor P k (boundaryCount G ([] : List (G.variables ι).Point)) → Prop}
    (hV : ∀ v, Q (SeamFactor.point (Sum.inl v) (V.coeffDegree (τ v)) fun _ => V.coeff (τ v)))
    (heta : ∀ p p', p ≠ p' → Q (SeamFactor.pair p p' (n + 1) D.eta))
    (s : GraphSlot V G τ ([] : List (G.variables ι).Point)) : Q (slotSeamFactor D Γ s) := by
  rcases s with (v | b) | g
  · exact hV v
  · exact b.elim0
  · simp only [slotSeamFactor]
    rcases e : Γ g with g' | a
    · exact heta _ _ (hΓ.1 g g' e).2.vertex_ne
    · exact a.elim0

/-- **The weights of a connected graph without fields for two families differ by a limit.** -/
theorem tendsto_graphWeight_sub (hW : IsSeamHeight P seam W t)
    (hfr : IsSeamFrame A es t ν W) (heW : ∀ x ∈ W, A.e x = es x + t x • ν)
    (hincl : G.incl = P.incl) (hn : n = 1) (harity : ∀ t, V.arity t = 3) {D E : GaugeWidth G}
    (hD : ∀ p : P.M × P.M, p.1 ∉ seam → p.2 ∉ seam →
      ∃ O ∈ 𝓝 p, ∀ᶠ h in 𝓝[>] 0, ∀ q ∈ O, D.eta h q = D.eta 0 q)
    (hE : ∀ p : P.M × P.M, p.1 ∉ seam → p.2 ∉ seam →
      ∃ O ∈ 𝓝 p, ∀ᶠ h in 𝓝[>] 0, ∀ q ∈ O, E.eta h q = E.eta 0 q)
    (hsm : ∀ᶠ h in 𝓝[>] 0, IsSmoothOnTwoPoints P (D.eta h) ∧ IsSmoothOnTwoPoints P (E.eta h))
    (hfam : HaveCommonFamilies seam W t es ν D.eta E.eta)
    (hΓ : IsGraph V G τ [] Γ) (hroot : IsRootedGraph k τ [] Γ)
    (hi : IsConfigurationIntegrable P.orientation P.boundaryOrientation
      (graphIntegrand V (E.data 0) τ [] Γ)) (d : ℤ) :
    Tendsto (fun h =>
        (graphWeight V (D.data h) P.orientation P.boundaryOrientation τ [] Γ).coeff d -
          (graphWeight V (E.data h) P.orientation P.boundaryOrientation τ [] Γ).coeff d) (𝓝[>] 0)
      (𝓝 ((graphWeight V (D.data 0) P.orientation P.boundaryOrientation τ [] Γ).coeff d -
        (graphWeight V (E.data 0) P.orientation P.boundaryOrientation τ [] Γ).coeff d)) := by
  classical
  set ς : ℂ := ((graphSign Γ : ℤ) : ℂ)
  set S := graphSlots V G τ ([] : List (G.variables ι).Point) Γ
  let F : List (SeamFactor P k (boundaryCount G ([] : List (G.variables ι).Point))) → ℝ →
      (Fin k → P.M) → (Fin (boundaryCount G ([] : List (G.variables ι).Point)) → P.N) →
      (Fin (k * (n + 1 + 1) + boundaryCount G ([] : List (G.variables ι).Point) * (n + 1)) →
        ConfigurationVector (n + 1) k (boundaryCount G ([] : List (G.variables ι).Point))) → ℂ :=
    fun L h x y w => ς * (seamIntegrand G L h x y w : ℂ)
  let I : List (SeamFactor P k (boundaryCount G ([] : List (G.variables ι).Point))) → ℝ → ℂ :=
    fun L h => configurationIntegral P.orientation P.boundaryOrientation (F L h)
  have hgraph : ∀ (D : GaugeWidth G) h,
      graphIntegrand V (D.data h) τ [] Γ = F (S.map (slotSeamFactor D Γ)) h := fun D h =>
    funext fun x => funext fun y => funext fun w => graphIntegrand_eq_seamIntegrand D hΓ h x y w
  -- the integrals with the first factors of `D` and the others of `E`
  have key : ∀ A B, A ++ B = S → IsConfigurationIntegrable P.orientation P.boundaryOrientation
        (F (A.map (slotSeamFactor D Γ) ++ B.map (slotSeamFactor E Γ)) 0) ∧
      Tendsto (fun h => I (A.map (slotSeamFactor D Γ) ++ B.map (slotSeamFactor E Γ)) h -
          I (S.map (slotSeamFactor E Γ)) h) (𝓝[>] 0)
        (𝓝 (I (A.map (slotSeamFactor D Γ) ++ B.map (slotSeamFactor E Γ)) 0 -
          I (S.map (slotSeamFactor E Γ)) 0)) := by
    intro A
    induction A using List.reverseRecOn with
    | nil =>
      rintro B rfl
      exact ⟨hgraph E 0 ▸ hi, by simp⟩
    | append_singleton A s ih =>
      intro B hB
      have hS : A ++ s :: B = S := by simpa using hB
      obtain ⟨h1, h2⟩ := ih (s :: B) hS
      rw [List.map_append, List.map_singleton, List.append_assoc, List.singleton_append]
      rw [List.map_cons] at h1 h2
      rcases s with (v | b) | g
      · exact ⟨h1, h2⟩
      · exact b.elim0
      rcases hg : Γ g with g' | a
      swap
      · exact a.elim0
      have hslot : ∀ D : GaugeWidth G, slotSeamFactor D Γ (Sum.inr g) =
          SeamFactor.pair g.vertex g'.vertex (n + 1) D.eta := fun D => by
        simp only [slotSeamFactor, hg]
      have hne := (hΓ.1 g g' hg).2.vertex_ne
      obtain ⟨v₀⟩ : Nonempty (Fin k) := by
        rcases g with g | g
        exacts [⟨g.1⟩, g.1.elim0]
      rw [hslot] at h1 h2 ⊢
      set C : SeamFactor P k (boundaryCount G ([] : List (G.variables ι).Point)) :=
        SeamFactor.pair g.vertex g'.vertex (n + 1) fun h => D.eta h - E.eta h
      let L := (A.map fun s => (slotSeamFactor D Γ s, seamEnds v₀ (slotSeamFactor D Γ s))) ++
        (C, v₀, v₀) :: B.map fun s => (slotSeamFactor E Γ s, seamEnds v₀ (slotSeamFactor E Γ s))
      have hL : L.map Prod.fst = A.map (slotSeamFactor D Γ) ++ C :: B.map (slotSeamFactor E Γ) := by
        simp [L, Function.comp_def]
      have hmem : ∀ Q : SeamFactor P k (boundaryCount G ([] : List (G.variables ι).Point)) → Prop,
          (∀ v, Q (SeamFactor.point (Sum.inl v) (V.coeffDegree (τ v)) fun _ => V.coeff (τ v))) →
          (∀ p p', p ≠ p' → Q (SeamFactor.pair p p' (n + 1) D.eta)) →
          (∀ p p', p ≠ p' → Q (SeamFactor.pair p p' (n + 1) E.eta)) → ∀ c, Q c →
          ∀ j ∈ A.map (slotSeamFactor D Γ) ++ c :: B.map (slotSeamFactor E Γ), Q j :=
          fun Q hV hQD hQE c hc j hj => by
        rcases List.mem_append.1 hj with hj | hj
        · obtain ⟨s, -, rfl⟩ := List.mem_map.1 hj
          exact slotSeamFactor_nil hΓ D hV hQD s
        rcases List.mem_cons.1 hj with rfl | hj
        · exact hc
        · obtain ⟨s, -, rfl⟩ := List.mem_map.1 hj
          exact slotSeamFactor_nil hΓ E hV hQE s
      have hloops : ∀ β : Finset (Fin k), β.Nonempty → HasLowLoops L Prod.snd n β := fun β hβ => by
        let p : Fin k × Fin k → Bool := fun q => decide (q.1 ≠ q.2 ∧ q.1 ∈ β ∧ q.2 ∈ β)
        let r : GraphSlot V G τ ([] : List (G.variables ι).Point) → Bool :=
          fun s => p (seamEnds v₀ (slotSeamFactor D Γ s))
        have hc : L.countP (fun q => p q.2) = A.countP r + B.countP r := by
          have h0 : p (v₀, v₀) = false := by simp [p]
          simp only [L, List.countP_append, List.countP_cons, List.countP_map, h0]
          refine congrArg₂ (· + ·) rfl (List.countP_congr fun s _ => ?_)
          simp only [Function.comp_apply, r, seamEnds_slotSeamFactor D E]
        have hfull : (innerHeads Γ β).card =
            A.countP r + (B.countP r + if r (Sum.inr g) then 1 else 0) := by
          have h0 : (List.finRange (graphSeamFactors D Γ).length).map (graphSeamFactors D Γ).get =
              graphSeamFactors D Γ := by rw [← List.ofFn_eq_map, List.ofFn_get]
          have h1 : (graphSeamFactors D Γ).countP (fun j => p (seamEnds v₀ j)) =
              (innerHeads Γ β).card := by
            rw [← countP_seamEnds_eq D hΓ v₀ β, ← congrArg (List.countP _) h0, List.countP_map]
            rfl
          rw [← h1, graphSeamFactors, List.countP_map, show graphSlots V G τ _ Γ = S from rfl, ← hS,
            List.countP_append, List.countP_cons]
          rfl
        refine Or.inr ⟨hn, lt_of_eq_of_lt (congrArg (2 * ·)
          ((List.countP_congr fun q _ => by simp [p]).trans hc)) ?_⟩
        by_cases hcl : IsClosedCluster Γ β
        · obtain rfl := eq_univ_of_isClosedCluster hΓ hroot hβ hcl
          have hr : r (Sum.inr g) = true := by
            simp only [r, p, hslot]
            rcases g with g | g
            · rcases g' with g' | g'
              · simpa [HalfEdge.vertex, seamEnds] using hne
              · exact g'.1.elim0
            · exact g.1.elim0
          have h := two_mul_card_innerHeads_le hΓ harity Finset.univ
          rw [if_pos hr] at hfull
          omega
        · have h := hasLowLoops_of_not_isClosedCluster D hΓ hn harity v₀ hcl
          have h0 := countP_seamEnds_eq D hΓ v₀ β
          have h1 := hβ.card_pos
          have h2 : (innerHeads Γ β).card ≤ β.card ∨ 2 * (innerHeads Γ β).card < 3 * β.card := by
            rw [← h0]
            refine h.imp (fun h => le_of_eq_of_le ?_ h) fun h => lt_of_eq_of_lt ?_ h.2
            · exact List.countP_congr fun i _ => by simp
            · exact congrArg (2 * ·) (List.countP_congr fun i _ => by simp)
          omega
      have hint : ∀ᶠ h in 𝓝[>] 0, ∀ c, (c.atWidth h).IsRegular → ∀ ς : ℂ,
          IsConfigurationIntegrable P.orientation P.boundaryOrientation fun x y w =>
            ς * (seamIntegrand G (A.map (slotSeamFactor D Γ) ++ c :: B.map (slotSeamFactor E Γ))
              h x y w : ℂ) := by
        filter_upwards [hsm] with h hh c hc ς
        exact isConfigurationIntegrable_seamIntegrand hincl hh.1
          (hmem (fun j => (j.atWidth h).IsRegular) (fun v => V.isSmooth (τ v))
            (fun p p' hp => ⟨hp, hh.1⟩) (fun p p' hp => ⟨hp, hh.2⟩) c hc) ς
      have hoff : ∀ x y, (∀ v, x v ∉ seam) → ∃ O ∈ 𝓝 (x, y), ∀ᶠ h in 𝓝[>] 0, ∀ p ∈ O,
          seamIntegrand G (L.map Prod.fst) h p.1 p.2 =
            seamIntegrand G (L.map Prod.fst) 0 p.1 p.2 := fun x y hx => by
        rw [hL]
        refine exists_eventually_seamIntegrand_eq_zero (hmem _
          (fun v => ⟨univ, univ_mem, Eventually.of_forall fun _ _ _ => rfl⟩)
          (fun p p' _ => exists_eventually_pair_eq_zero hW hincl hD hx y p p')
          (fun p p' _ => exists_eventually_pair_eq_zero hW hincl hE hx y p p') C
          (exists_eventually_pair_eq_zero hW hincl (fun p h1 h2 => ?_) hx y _ _))
        obtain ⟨O, hO, h⟩ := hD p h1 h2
        obtain ⟨O', hO', h'⟩ := hE p h1 h2
        exact ⟨O ∩ O', inter_mem hO hO', (h.and h').mono fun h hh q hq =>
          congrArg₂ (· - ·) (hh.1 q hq.1) (hh.2 q hq.2)⟩
      obtain ⟨h3, h4⟩ := tendsto_configurationIntegral_of_ends (G := G) hW hfr heW hincl L ς
        hloops (by
          filter_upwards [hint, hsm] with h hh hh'
          rw [hL]
          simpa using hh C ⟨hne, hh'.1.sub hh'.2⟩ 1) hoff fun c e u₀ hb he => by
          obtain ⟨s, hs, hu₀, hsA, K, hK⟩ := hfam k _ c e u₀ hb he
          refine ⟨s, hs, hu₀, hsA, K, fun q hq => ?_⟩
          rcases List.mem_append.1 hq with hq | hq
          · obtain ⟨s, -, rfl⟩ := List.mem_map.1 hq
            exact slotSeamFactor_nil (Q := fun j => K.HasSeamFamily es ν j (seamEnds v₀ j)) hΓ D
              (fun v => hasSeamFamily_fixedPoint K es ν hW hs _ (V.isSmooth (τ v)) _)
              (fun p p' hp => (hK v₀ p p' hp).1) s
          rcases List.mem_cons.1 hq with rfl | hq
          · exact (hK v₀ _ _ hne).2.2
          · obtain ⟨s, -, rfl⟩ := List.mem_map.1 hq
            exact slotSeamFactor_nil (Q := fun j => K.HasSeamFamily es ν j (seamEnds v₀ j)) hΓ E
              (fun v => hasSeamFamily_fixedPoint K es ν hW hs _ (V.isSmooth (τ v)) _)
              (fun p p' hp => (hK v₀ p p' hp).2.1) s
      rw [hL] at h3 h4
      -- the integrals add
      have hadd : ∀ h, F (A.map (slotSeamFactor D Γ) ++
          SeamFactor.pair g.vertex g'.vertex (n + 1) D.eta :: B.map (slotSeamFactor E Γ)) h =
          fun x y w => F (A.map (slotSeamFactor D Γ) ++ SeamFactor.pair g.vertex g'.vertex (n + 1)
              E.eta :: B.map (slotSeamFactor E Γ)) h x y w +
            F (A.map (slotSeamFactor D Γ) ++ C :: B.map (slotSeamFactor E Γ)) h x y w := fun h =>
        funext fun x => funext fun y => funext fun w => by
          simp only [F]
          rw [seamIntegrand_pair_eq_add _ _ _ _ D.eta E.eta, Complex.ofReal_add, mul_add]
      refine ⟨hadd 0 ▸ isConfigurationIntegrable_add h1 h3, ?_⟩
      have hI : ∀ h, IsConfigurationIntegrable P.orientation P.boundaryOrientation
            (F (A.map (slotSeamFactor D Γ) ++
              SeamFactor.pair g.vertex g'.vertex (n + 1) E.eta :: B.map (slotSeamFactor E Γ)) h) →
          IsConfigurationIntegrable P.orientation P.boundaryOrientation
            (F (A.map (slotSeamFactor D Γ) ++ C :: B.map (slotSeamFactor E Γ)) h) →
          I (A.map (slotSeamFactor D Γ) ++ SeamFactor.pair g.vertex g'.vertex (n + 1) D.eta ::
              B.map (slotSeamFactor E Γ)) h - I (S.map (slotSeamFactor E Γ)) h =
            I (A.map (slotSeamFactor D Γ) ++ SeamFactor.pair g.vertex g'.vertex (n + 1) E.eta ::
              B.map (slotSeamFactor E Γ)) h - I (S.map (slotSeamFactor E Γ)) h +
                I (A.map (slotSeamFactor D Γ) ++ C :: B.map (slotSeamFactor E Γ)) h :=
          fun h h5 h6 => by
        simp only [I]
        rw [hadd h, configurationIntegral_add h5 h6]
        ring
      rw [hI 0 h1 h3]
      refine (h2.add h4).congr' ?_
      filter_upwards [hint, hsm] with h hh hh'
      exact (hI h (hh (SeamFactor.pair g.vertex g'.vertex (n + 1) E.eta) ⟨hne, hh'.2⟩ ς)
        (hh C ⟨hne, hh'.1.sub hh'.2⟩ ς)).symm
  have hlim := (key S [] (List.append_nil S)).2
  rw [List.map_nil, List.append_nil] at hlim
  have hw : ∀ (D : GaugeWidth G) h,
      (graphWeight V (D.data h) P.orientation P.boundaryOrientation τ [] Γ).coeff d =
        if graphExponent (G := G) Γ = d then
          graphConstant (G := G) Γ * I (S.map (slotSeamFactor D Γ)) h else 0 := fun D h => by
    change (hbarMonomial (graphConstant (G := G) Γ * configurationIntegral P.orientation
      P.boundaryOrientation (graphIntegrand V (D.data h) τ [] Γ)) (graphExponent (G := G) Γ)).coeff
        d = _
    rw [hgraph D h, hbarMonomial, ← LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    rfl
  simp only [hw]
  by_cases hd : graphExponent (G := G) Γ = d
  · simp only [if_pos hd, ← mul_sub]
    exact hlim.const_mul _
  · simp only [if_neg hd]
    exact tendsto_const_nhds

end Families

end StatementNotions.BVBFV
