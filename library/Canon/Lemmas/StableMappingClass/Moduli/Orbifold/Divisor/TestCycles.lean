/-
Purity downstairs, tested by cycles at densely many points.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Divisor.Arrangement
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Divisor.Chart

/-!
# Purity tested by cycles

Let a closed set `S` of an orbifold lie, in charts, in finitely many hyperplanes of some
coordinates.  Two cocycles of degree two vanishing off `S` are proportional near a general point
of `S`.  So if at densely many points of `S` there are arbitrarily small relative cycles on which
`T` vanishes and `T₀` does not, `T` kills all relative cycles of the union of the charts.

Route: in coordinates `killsRelCycles_of_subset_arrangement`; a multiple of `T₀` is subtracted
so that the difference vanishes on one triangle, which spreads to the image of a ball by the
union over its translates.

## Main definitions

* `StableMappingClass.Moduli.OrbifoldChart.InHyperplanes c S`: the hypothesis on a chart.

## Main results

* `StableMappingClass.Moduli.killsRelCycles_of_testCycles`: the statement.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Topology

universe u

noncomputable section

namespace StableMappingClass.Moduli

section Coordinates

variable {E : Type} [TopologicalSpace E] (e : OpenPartialHomeomorph E E) {O S : Set E}
  {k : ℕ} {T : singularCochain E ℂ k}

/-- The inverse of coordinates on their target. -/
def symmMap : C(e.target, E) :=
  ⟨fun v => e.symm v, e.continuousOn_symm.domRestrict⟩

/-- A cocycle in coordinates. -/
theorem isRelCocycleOn_coordinates (hT : IsRelCocycleOn S O T) :
    IsRelCocycleOn (e.symm ⁻¹' S) (e.target ∩ e.symm ⁻¹' O) (pullOn (symmMap e) T) :=
  isRelCocycleOn_pullOn _ inter_subset_left (fun _ hv => hv.2) (fun _ _ hv => hv) hT

/-- **Coordinates.**  A cochain kills the relative cycles when it does in coordinates. -/
theorem killsRelCycles_of_coordinates (hO : O ⊆ e.source)
    (h : KillsRelCycles (e.symm ⁻¹' S) (e.target ∩ e.symm ⁻¹' O) (pullOn (symmMap e) T)) :
    KillsRelCycles S O T := by
  intro z hz hdz
  obtain ⟨b, rfl⟩ := exists_eq_push_subset hz
  let g : C(O, e.target) := ⟨fun v => ⟨e v, e.map_source (hO v.2)⟩,
    (e.continuousOn.mono hO).domRestrict.subtype_mk _⟩
  have hg : ∀ v : O, e.symm (g v) = v := fun v => e.left_inv (hO v.2)
  have hval : Finsupp.linearCombination ℤ T (singularChainPush k (subsetInclusion O) b) =
      Finsupp.linearCombination ℤ (pullOn (symmMap e) T)
        (singularChainPush k (subsetInclusion e.target) (singularChainPush k g b)) := by
    rw [value_pullOn, linearCombination_singularChainTransport (R := ℂ),
      ← linearCombination_singularCochainMap_eq (R := ℂ),
      ← linearCombination_singularCochainMap_eq (R := ℂ)]
    exact congrArg (fun φ => Finsupp.linearCombination ℤ φ b)
      (funext fun σ => congrArg T (SingularSimplex.ext_toMap fun t => (hg _).symm))
  rw [hval]
  have hdb := boundary_mem_of_push hdz
  refine h _ ?_ ?_
  · rw [← singularChainPush_comp]
    refine singularChainPush_mem_singularChainsIn_of_forall _ _ (fun v => ?_) b
    exact ⟨(g v).2, show e.symm (g v) ∈ O from (hg v).symm ▸ v.2⟩
  · rw [← singularChainPush_comp, singularChainBoundary_singularChainPush]
    refine singularChainPush_mem_singularChainsIn _ _
      (T := (e.target ∩ e.symm ⁻¹' O) \ e.symm ⁻¹' S) (fun v hv => ?_) hdb
    exact ⟨⟨(g v).2, show e.symm (g v) ∈ O from (hg v).symm ▸ v.2⟩,
      fun h' : e.symm (g v) ∈ S => hv.2 ((hg v) ▸ h')⟩

end Coordinates

namespace OrbifoldChart

variable {d : ℕ} {X : Type u} [TopologicalSpace X] (c : OrbifoldChart d X) {S : Set X} {k : ℕ}

/-- In the chart the set lies in finitely many hyperplanes of some coordinates of the domain. -/
def InHyperplanes (S : Set X) : Prop :=
  ∃ (n : ℕ) (ℓ : Fin n → (Fin d → ℂ) →L[ℂ] ℂ)
    (e : OpenPartialHomeomorph (Fin d → ℂ) (Fin d → ℂ)), c.source ⊆ e.source ∧
    (∀ i, ℓ i ≠ 0) ∧ ∀ v ∈ c.source, c.toFun v ∈ S → ∃ i, ℓ i (e v) = 0

variable {c}

/-- The part of an open subset of the domain off the preimage of a closed set is open. -/
theorem isOpen_sdiff_preimage (hSc : IsClosed S) {O : Set (Fin d → ℂ)} (hO : IsOpen O)
    (hOc : O ⊆ c.source) : IsOpen (O \ c.toFun ⁻¹' S) :=
  (c.continuousOn.mono hOc).isOpen_inter_preimage hO hSc.isOpen_compl

/-- Degrees less than two upstairs. -/
theorem InHyperplanes.killsRelCycles_of_subset_source (hc : c.InHyperplanes S) (hSc : IsClosed S)
    {O : Set (Fin d → ℂ)} (hO : IsOpen O) (hOc : O ⊆ c.source) (hk : k < 2)
    {T : singularCochain (Fin d → ℂ) ℂ k} (hT : IsRelCocycleOn (c.toFun ⁻¹' S) O T) :
    KillsRelCycles (c.toFun ⁻¹' S) O T := by
  obtain ⟨n, ℓ, e, hce, hℓ, hS⟩ := hc
  refine killsRelCycles_of_coordinates e (hOc.trans hce)
    (killsRelCycles_of_subset_arrangement Finset.univ (ℓ := ℓ) (fun i _ => hℓ i) hk.le
      (e.isOpen_inter_preimage_symm hO) ?_ ?_ (isRelCocycleOn_coordinates e hT)
      fun h => absurd h hk.ne)
  · have := e.isOpen_inter_preimage_symm (isOpen_sdiff_preimage hSc hO hOc)
    rwa [preimage_sdiff, ← inter_sdiff_assoc] at this
  · rintro v ⟨⟨hvt, hvO⟩, hvS⟩
    obtain ⟨i, hi⟩ := hS _ (hOc hvO) hvS
    rw [e.right_inv hvt] at hi
    exact ⟨i, Finset.mem_univ i, hi⟩

variable (c)

/-- The pull-back is invariant: it kills the relative cycles of a translate. -/
theorem killsRelCycles_image_act (γ : c.G) {O : Set (Fin d → ℂ)} (hOc : O ⊆ c.source)
    {T : singularCochain X ℂ k}
    (h : KillsRelCycles (c.toFun ⁻¹' S) O (c.pullCochain T)) :
    KillsRelCycles (c.toFun ⁻¹' S) (c.act γ '' O) (c.pullCochain T) := by
  intro z hz hdz
  let g : C(Fin d → ℂ, Fin d → ℂ) := ⟨c.act γ⁻¹, (c.act γ⁻¹).continuous⟩
  have hinv : ∀ v, c.act γ⁻¹ (c.act γ v) = v := fun v => by
    rw [← ContinuousLinearEquiv.trans_apply]
    change (c.act γ⁻¹ * c.act γ) v = v
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  have hact : ∀ v ∈ c.source, c.toFun (c.act γ⁻¹ v) = c.toFun v := fun v hv =>
    ((c.eq_iff v hv _ (c.act_mem _ v hv)).2 ⟨γ⁻¹, rfl⟩).symm
  have hmem : ∀ v ∈ c.act γ '' O, c.act γ⁻¹ v ∈ O := by
    rintro _ ⟨v, hv, rfl⟩
    rwa [hinv]
  have hsrc : c.act γ '' O ⊆ c.source := by
    rintro _ ⟨v, hv, rfl⟩
    exact c.act_mem γ v (hOc hv)
  obtain ⟨b, rfl⟩ := exists_eq_push_subset (singularChainsIn_mono hsrc k hz)
  have hval : Finsupp.linearCombination ℤ (c.pullCochain T)
      (singularChainPush k (subsetInclusion c.source) b) =
      Finsupp.linearCombination ℤ (c.pullCochain T)
        (singularChainPush k g (singularChainPush k (subsetInclusion c.source) b)) := by
    let g' : C(c.source, c.source) := ⟨fun v => ⟨c.act γ⁻¹ v, c.act_mem _ _ v.2⟩,
      ((c.act γ⁻¹).continuous.comp continuous_subtype_val).subtype_mk _⟩
    rw [← singularChainPush_comp, show g.comp (subsetInclusion c.source) =
      (subsetInclusion c.source).comp g' from rfl, singularChainPush_comp]
    refine (value_pullOn _ _ _).trans (Eq.trans ?_ (value_pullOn _ _ _).symm)
    rw [linearCombination_singularChainTransport (R := ℂ),
      linearCombination_singularChainTransport (R := ℂ),
      ← linearCombination_singularCochainMap_eq (R := ℂ)]
    exact congrArg (fun φ => Finsupp.linearCombination ℤ φ b)
      (funext fun σ => congrArg T
        (SingularSimplex.ext_toMap fun t => (hact _ (Subtype.prop _)).symm))
  rw [hval]
  refine h _ (singularChainPush_mem_singularChainsIn _ g hmem hz) ?_
  rw [singularChainBoundary_singularChainPush]
  exact singularChainPush_mem_singularChainsIn _ g (T := O \ c.toFun ⁻¹' S)
    (fun v hv => ⟨hmem v hv.1, fun hS => hv.2 (show c.toFun v ∈ S by
      rw [← hact v (hsrc hv.1)]; exact hS)⟩) hdz

variable {c} [Small.{0} X]

/-- **From the domain to the image.**  A cocycle of degree two kills the relative cycles of the
image of an open subset of the domain when its pull-back kills those of the subset. -/
theorem InHyperplanes.killsRelCycles_image (hc : c.InHyperplanes S) (hSc : IsClosed S)
    {O : Set (Fin d → ℂ)} (hO : IsOpen O) (hOc : O ⊆ c.source) {T : singularCochain X ℂ 2}
    (hT : IsRelCocycleOn S c.target T)
    (h : KillsRelCycles (c.toFun ⁻¹' S) O (c.pullCochain T)) :
    KillsRelCycles S (c.toFun '' O) T := by
  classical
  have hsub : c.toFun '' O ⊆ c.target := image_mono hOc
  refine c.killsRelCycles_of_pullCochain hSc (fun _ _ => Iff.rfl) (c.isOpen_image O hOc hO) hsub
    (hT.mono hsub) ?_
  have hpre : c.source ∩ c.toFun ⁻¹' (c.toFun '' O) ⊆ ⋃ γ, c.act γ '' O := by
    rintro v ⟨hv, w, hw, hwv⟩
    obtain ⟨γ, hγ⟩ := (c.eq_iff w (hOc hw) v hv).1 hwv
    exact mem_iUnion.2 ⟨γ, w, hw, hγ⟩
  have hopen : ∀ γ : c.G, IsOpen (c.act γ '' O) ∧ c.act γ '' O ⊆ c.source := fun γ =>
    ⟨(c.act γ).toHomeomorph.isOpenMap O hO, by
      rintro _ ⟨v, hv, rfl⟩
      exact c.act_mem γ v (hOc hv)⟩
  have hT' : IsRelCocycleOn (c.toFun ⁻¹' S) c.source (c.pullCochain T) := by
    have := c.isRelCocycleOn_pullCochain (S' := c.toFun ⁻¹' S) (fun _ _ => Iff.rfl) hT
    have hsrc : c.source ∩ c.toFun ⁻¹' c.target = c.source :=
      inter_eq_left.2 fun v hv => mem_preimage.2 (mem_image_of_mem _ hv)
    rwa [hsrc] at this
  suffices H : ∀ t : Finset c.G,
      KillsRelCycles (c.toFun ⁻¹' S) (⋃ γ ∈ t, c.act γ '' O) (c.pullCochain T) from
    (killsRelCycles_iUnion_of_finset (fun γ => (hopen γ).1) H).mono hpre
  intro t
  induction t using Finset.induction with
  | empty => simpa using killsRelCycles_empty _
  | insert γ t _ ih =>
    rw [Finset.set_biUnion_insert]
    -- the preimage of `S` is closed in the domain only, so add what is outside
    have hS' : IsClosed (c.toFun ⁻¹' S ∪ c.sourceᶜ) := by
      rw [← isOpen_compl_iff, compl_union, compl_compl, inter_comm]
      exact isOpen_sdiff_preimage hSc c.isOpen_source subset_rfl
    have hout : ∀ {V : Set (Fin d → ℂ)}, V ⊆ c.source →
        V \ (c.toFun ⁻¹' S ∪ c.sourceᶜ) = V \ c.toFun ⁻¹' S := fun hV => by
      ext v
      exact ⟨fun h => ⟨h.1, fun h' => h.2 (Or.inl h')⟩,
        fun h => ⟨h.1, fun h' => h'.elim h.2 (fun h'' => h'' (hV h.1))⟩⟩
    have hkills : ∀ {j : ℕ} {V : Set (Fin d → ℂ)} {φ : singularCochain (Fin d → ℂ) ℂ j},
        V ⊆ c.source → (KillsRelCycles (c.toFun ⁻¹' S) V φ ↔
          KillsRelCycles (c.toFun ⁻¹' S ∪ c.sourceᶜ) V φ) := fun hV => by
      simp only [KillsRelCycles, hout hV]
    have hrel : ∀ {j : ℕ} {V : Set (Fin d → ℂ)} {φ : singularCochain (Fin d → ℂ) ℂ j},
        V ⊆ c.source → (IsRelCocycleOn (c.toFun ⁻¹' S) V φ ↔
          IsRelCocycleOn (c.toFun ⁻¹' S ∪ c.sourceᶜ) V φ) := fun hV => by
      simp only [IsRelCocycleOn, hout hV]
    have h1 := (hopen γ).2
    have h2 : (⋃ δ ∈ t, c.act δ '' O) ⊆ c.source := iUnion₂_subset fun δ _ => (hopen δ).2
    rw [hkills (union_subset h1 h2)]
    refine KillsRelCycles.union hS' (hopen γ).1 (isOpen_biUnion fun δ _ => (hopen δ).1)
      ((hrel (union_subset h1 h2)).1 (hT'.mono (union_subset h1 h2)))
      ((hkills h1).1 (c.killsRelCycles_image_act γ hOc h)) ((hkills h2).1 ih) fun j hj T' hT'' => ?_
    have h12 : c.act γ '' O ∩ (⋃ δ ∈ t, c.act δ '' O) ⊆ c.source := inter_subset_left.trans h1
    exact (hkills h12).1 (hc.killsRelCycles_of_subset_source hSc
      ((hopen γ).1.inter (isOpen_biUnion fun δ _ => (hopen δ).1)) h12 (by omega)
      ((hrel h12).2 hT''))

/-- **One chart.**  Test cycles at densely many points of `S` show that `T` kills the relative
cycles of the target. -/
theorem InHyperplanes.killsRelCycles_target (hc : c.InHyperplanes S) (hSc : IsClosed S)
    {T T₀ : singularCochain X ℂ 2} (hT : IsRelCocycleOn S c.target T)
    (hT₀ : IsRelCocycleOn S c.target T₀) {D : Set X} (hD : S ∩ c.target ⊆ closure D)
    (htest : ∀ y ∈ D, ∀ W : Set X, IsOpen W → y ∈ W →
      ∃ z ∈ singularChainsIn X W 2, singularChainBoundary X 2 z ∈ singularChainsIn X (W \ S) 1 ∧
        Finsupp.linearCombination ℤ T z = 0 ∧ Finsupp.linearCombination ℤ T₀ z ≠ 0) :
    KillsRelCycles S c.target T := by
  obtain ⟨n, ℓ, e, hce, hℓ, hS⟩ := id hc
  have hsrc : c.source ∩ c.toFun ⁻¹' c.target = c.source :=
    inter_eq_left.2 fun v hv => mem_image_of_mem _ hv
  have hpull : ∀ {T : singularCochain X ℂ 2}, IsRelCocycleOn S c.target T →
      IsRelCocycleOn (c.toFun ⁻¹' S) c.source (c.pullCochain T) := fun hT => by
    have := c.isRelCocycleOn_pullCochain (S' := c.toFun ⁻¹' S) (fun _ _ => Iff.rfl) hT
    rwa [hsrc] at this
  refine c.killsRelCycles_of_pullCochain hSc (fun _ _ => Iff.rfl) c.isOpen_target subset_rfl hT ?_
  rw [hsrc]
  refine killsRelCycles_of_coordinates e hce ?_
  set O' := e.target ∩ e.symm ⁻¹' c.source
  set S' := e.symm ⁻¹' (c.toFun ⁻¹' S)
  have hO' : IsOpen O' := e.isOpen_inter_preimage_symm c.isOpen_source
  have hO'S : IsOpen (O' \ S') := by
    convert e.isOpen_inter_preimage_symm
      (isOpen_sdiff_preimage hSc c.isOpen_source (subset_refl c.source)) using 1
    ext v
    simp [O', S', and_assoc]
  have hSA : O' ∩ S' ⊆ arrangement Finset.univ ℓ := by
    rintro v ⟨⟨hvt, hvO⟩, hvS⟩
    obtain ⟨i, hi⟩ := hS _ hvO hvS
    rw [e.right_inv hvt] at hi
    exact ⟨i, Finset.mem_univ i, hi⟩
  refine killsRelCycles_of_subset_arrangement Finset.univ (fun i _ => hℓ i) le_rfl hO' hO'S hSA
    (isRelCocycleOn_coordinates e (hpull hT)) fun _ i _ p hp hgen => ?_
  -- a ball around `p` meeting only the hyperplane of `i`
  obtain ⟨r, hr, hball⟩ : ∃ r > (0 : ℝ), ∀ v ∈ Metric.ball p r,
      v ∈ O' ∧ ∀ j, ℓ j v = 0 → ℓ i v = 0 := by
    refine Metric.eventually_nhds_iff_ball.1 ((hO'.eventually_mem hp).and
      (Filter.eventually_all.2 fun j => ?_))
    by_cases hjp : ℓ j p = 0
    · exact Filter.Eventually.of_forall fun v => (hgen.2 j (Finset.mem_univ j) hjp v).1
    · exact (((ℓ j).continuous.tendsto p).eventually_ne hjp).mono fun v hv h => absurd h hv
  set B := Metric.ball p r with hB
  have hBH : ∀ v ∈ B, v ∈ arrangement Finset.univ ℓ ↔ ℓ i v = 0 := fun v hv =>
    ⟨fun ⟨j, _, hj⟩ => (hball v hv).2 j hj, fun h => ⟨i, Finset.mem_univ i, h⟩⟩
  obtain ⟨u, hu⟩ : ∃ u, ℓ i u ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hℓ i (ContinuousLinearMap.ext hall)
  obtain ⟨ε, hε⟩ : ∃ ε, ℓ i ε = 1 :=
    ⟨(ℓ i u)⁻¹ • u, by simp [hu]⟩
  have hrelB : ∀ {T : singularCochain X ℂ 2}, IsRelCocycleOn S c.target T →
      IsRelCocycleOn {v | ℓ i v = 0} B (pullOn (symmMap e) (c.pullCochain T)) := fun hT =>
    have h := isRelCocycleOn_coordinates e (hpull hT)
    ⟨h.1.mono fun v hv => ⟨(hball v hv.1).1, fun h' => hv.2 ((hBH v hv.1).1
      (hSA ⟨(hball v hv.1).1, h'⟩))⟩, h.2.mono fun v hv => (hball v hv).1⟩
  refine ⟨B, Metric.isOpen_ball, Metric.mem_ball_self hr, fun z hz hdz => ?_⟩
  suffices hkill : KillsRelCycles {v | ℓ i v = 0} B (pullOn (symmMap e) (c.pullCochain T)) from
    hkill z hz (singularChainsIn_mono (T := B \ {v | ℓ i v = 0})
      (fun v hv => ⟨hv.1, fun h => hv.2 ((hBH v hv.1).2 h)⟩) _ hdz)
  by_cases hfull : ∃ q ∈ B, ℓ i q = 0 ∧ q ∉ S'
  · -- part of the hyperplane lies off `S`
    obtain ⟨q, hqB, hqH, hqS⟩ := hfull
    refine killsRelCycles_of_meets (ℓ i) hε Metric.isOpen_ball (convex_ball p r)
      (Metric.isOpen_ball.inter hO'S) inter_subset_left ⟨hqB, (hball q hqB).1, hqS⟩ hqH (hrelB hT)
      (killsRelCycles_of_isVanishingOn ?_)
    exact (isRelCocycleOn_coordinates e (hpull hT)).1.mono inter_subset_right
  push Not at hfull
  set O := c.source ∩ (e.source ∩ e ⁻¹' B)
  have hO : IsOpen O := c.isOpen_source.inter (e.isOpen_inter_preimage Metric.isOpen_ball)
  -- vanishing on the ball passes to its image below
  have hdown : ∀ {T : singularCochain X ℂ 2}, IsRelCocycleOn S c.target T →
      KillsRelCycles {v | ℓ i v = 0} B (pullOn (symmMap e) (c.pullCochain T)) →
      KillsRelCycles S (c.toFun '' O) T := fun {T} hT hk => by
    refine hc.killsRelCycles_image hSc hO inter_subset_left hT
      (killsRelCycles_of_coordinates e (fun v hv => hv.2.1) fun z hz hdz => ?_)
    have hsub : e.target ∩ e.symm ⁻¹' O ⊆ B := fun v hv => by
      have h : e (e.symm v) ∈ B := hv.2.2.2
      rwa [e.right_inv hv.1] at h
    refine hk z (singularChainsIn_mono hsub 2 hz) (singularChainsIn_mono ?_ _ hdz)
    exact fun v hv => ⟨hsub hv.1, fun h => hv.2 (hfull v (hsub hv.1) h)⟩
  obtain ⟨a, ha, haB⟩ := exists_triangle_mem ε Metric.isOpen_ball (Metric.mem_ball_self (x := p) hr)
  have hvanish : ∀ {T : singularCochain X ℂ 2}, IsRelCocycleOn S c.target T →
      Finsupp.linearCombination ℤ (pullOn (symmMap e) (c.pullCochain T)) (discChain p ε a) = 0 →
      KillsRelCycles {v | ℓ i v = 0} B (pullOn (symmMap e) (c.pullCochain T)) := fun hT h0 =>
    killsRelCycles_of_triangle (ℓ i) hε Metric.isOpen_ball (convex_ball p r) hgen.1 ha haB
      (hrelB hT) h0
  have hy₀ : c.toFun (e.symm p) ∈ c.toFun '' O := mem_image_of_mem _
    ⟨hp.2, e.map_target hp.1, show e (e.symm p) ∈ B by
      rw [e.right_inv hp.1]
      exact Metric.mem_ball_self hr⟩
  obtain ⟨y, hyW, hyD⟩ := mem_closure_iff.1
    (hD ⟨show c.toFun (e.symm p) ∈ S from hfull p (Metric.mem_ball_self hr) hgen.1,
      mem_image_of_mem _ hp.2⟩) _ (c.isOpen_image O inter_subset_left hO) hy₀
  obtain ⟨w, hw, hdw, hTw, hT₀w⟩ := htest y hyD _ (c.isOpen_image O inter_subset_left hO) hyW
  set lam₀ := Finsupp.linearCombination ℤ (pullOn (symmMap e) (c.pullCochain T₀)) (discChain p ε a)
  have h₀ : lam₀ ≠ 0 := fun h => hT₀w (hdown hT₀ (hvanish hT₀ h) w hw hdw)
  set μ := Finsupp.linearCombination ℤ (pullOn (symmMap e) (c.pullCochain T)) (discChain p ε a)
  have hrel : IsRelCocycleOn S c.target (T - (μ / lam₀) • T₀) :=
    ⟨hT.1.sub (hT₀.1.smul _), by rw [map_sub, LinearMap.map_smul]; exact hT.2.sub (hT₀.2.smul _)⟩
  have hlin : pullOn (symmMap e) (c.pullCochain (T - (μ / lam₀) • T₀)) =
      pullOn (symmMap e) (c.pullCochain T) -
        (μ / lam₀) • pullOn (symmMap e) (c.pullCochain T₀) := by
    simp only [OrbifoldChart.pullCochain, pullOn_sub, pullOn_smul]
  have hdiff := hdown hrel (hvanish hrel (by
    rw [hlin, linearCombination_sub_cochain, linearCombination_smul_cochain, smul_eq_mul,
      div_mul_cancel₀ _ h₀, sub_self])) w hw hdw
  rw [linearCombination_sub_cochain, linearCombination_smul_cochain, hTw, zero_sub, neg_eq_zero,
    smul_eq_mul, mul_eq_zero, div_eq_zero_iff] at hdiff
  exact hvanish hT ((hdiff.resolve_right hT₀w).resolve_right h₀)

end OrbifoldChart

/-- **Purity tested by cycles.**  On a union of chart targets in each of which `S` lies in
hyperplanes, `T` kills all relative cycles when at densely many points of `S` small relative
cycles have `T` zero and `T₀` non-zero. -/
theorem killsRelCycles_of_testCycles {d : ℕ} {X : Type u} [TopologicalSpace X] [Small.{0} X]
    {S : Set X} (hSc : IsClosed S) {ι : Type*} (c : ι → OrbifoldChart d X)
    (hc : ∀ i, (c i).InHyperplanes S) {T T₀ : singularCochain X ℂ 2}
    (hT : IsRelCocycleOn S (⋃ i, (c i).target) T)
    (hT₀ : IsRelCocycleOn S (⋃ i, (c i).target) T₀) {D : Set X}
    (hD : S ∩ (⋃ i, (c i).target) ⊆ closure D)
    (htest : ∀ y ∈ D, ∀ W : Set X, IsOpen W → y ∈ W →
      ∃ z ∈ singularChainsIn X W 2, singularChainBoundary X 2 z ∈ singularChainsIn X (W \ S) 1 ∧
        Finsupp.linearCombination ℤ T z = 0 ∧ Finsupp.linearCombination ℤ T₀ z ≠ 0) :
    KillsRelCycles S (⋃ i, (c i).target) T := by
  classical
  refine killsRelCycles_iUnion_of_finset (fun i => (c i).isOpen_target) fun t => ?_
  induction t using Finset.induction with
  | empty => simpa using killsRelCycles_empty T
  | insert i t _ ih =>
    rw [Finset.set_biUnion_insert]
    have hi : (c i).target ⊆ ⋃ j, (c j).target := subset_iUnion_of_subset i subset_rfl
    refine KillsRelCycles.union hSc (c i).isOpen_target
      (isOpen_biUnion fun j _ => (c j).isOpen_target)
      (hT.mono (union_subset hi
        (iUnion₂_subset fun j _ => subset_iUnion_of_subset j subset_rfl)))
      ((hc i).killsRelCycles_target hSc (hT.mono hi) (hT₀.mono hi)
        ((inter_subset_inter_right S hi).trans hD) htest) ih fun j hj T' hT' => ?_
    have hW : IsOpen ((c i).target ∩ ⋃ j ∈ t, (c j).target) :=
      (c i).isOpen_target.inter (isOpen_biUnion fun j _ => (c j).isOpen_target)
    exact (c i).killsRelCycles_of_pullCochain hSc (fun _ _ => Iff.rfl) hW inter_subset_left hT'
      ((hc i).killsRelCycles_of_subset_source hSc ((c i).isOpen_over hW) inter_subset_left
        (by omega) ((c i).isRelCocycleOn_pullCochain (fun _ _ => Iff.rfl) hT'))

end StableMappingClass.Moduli
