import Canon.Lemmas.Bordism.Higher.Parametrization
import Canon.Lemmas.Supplements.CobordismAction.PictureProduct

/-!
# Relations between positions and points of space without parameter

A submanifold of `ℝ^a × ℝ³` is a relation between positions in `ℝ^a` and points of space, the same
at all parameters.  Local parametrizations with a smooth left inverse give its local equations and
its vertical vectors.  A manifold with corners that is a product near a coordinate hyperplane has a
double along it.

## Main definitions

* `Supplements.constantRelation l E`: the relation `E` at all parameters.
* `Supplements.doubleAlong i M`: the double along the hyperplane of the coordinate `i`.

## Main results

* `Supplements.isPictureRelation_constantRelation`: when it has products with pictures.
* `Supplements.exists_isLocalEquation_of_leftInverse`: equations of a parametrized set.
* `Supplements.IsSymmetricNear.exists_isLocalEquation`: equations of a double.
-/

open scoped ContDiff Topology
open HigherBord HigherFusion

noncomputable section

namespace Supplements

variable {a b l : ℕ}

/-- A parametrized set with a smooth left inverse of the parametrization is given by equations near
the point with the parameter `t`, and its tangent vectors are those of the parametrization. -/
theorem exists_isLocalEquation_of_leftInverse {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {d : ℕ} {E : Set V} {h : (Fin d → ℝ) → V} {g : V → Fin d → ℝ}
    {t : Fin d → ℝ} (hh : ContDiff ℝ ∞ h) (hg : ContDiff ℝ ∞ g)
    (hgh : ∀ᶠ t' in 𝓝 t, g (h t') = t') (hE : ∀ᶠ v in 𝓝 (h t), v ∈ E ↔ h (g v) = v) :
    ∃ (c : ℕ) (F : V → Fin c → ℝ), c + d = Module.finrank ℝ V ∧ IsLocalEquation E (h t) F ∧
      ∀ v, fderiv ℝ F (h t) v = 0 ↔ ∃ u, fderiv ℝ h t u = v := by
  obtain ⟨U', hU', hU'o, ht⟩ := eventually_nhds_iff.1 hgh
  obtain ⟨W', hW', hW'o, hx⟩ := eventually_nhds_iff.1 hE
  have hgt : g (h t) = t := hU' t ht
  have hinj : Function.Injective (fderiv ℝ h t) := by
    have h₁ := ((hg.differentiable (by simp)) (h t)).hasFDerivAt.comp t
      ((hh.differentiable (by simp)) t).hasFDerivAt
    have h₂ : HasFDerivAt (g ∘ h) (ContinuousLinearMap.id ℝ (Fin d → ℝ)) t :=
      (hasFDerivAt_id t).congr_of_eventuallyEq (hgh.mono fun t' ht' => ht')
    have h₃ := h₁.unique h₂
    exact Function.LeftInverse.injective (g := fderiv ℝ g (h t)) fun u => congrArg (· u) h₃
  obtain ⟨c, F, hc, hF, hker⟩ := exists_isLocalEquation_of_parametrization (M := E) (g := g)
    (U := U' ∩ h ⁻¹' (W' ∩ g ⁻¹' U')) (W := W' ∩ g ⁻¹' U')
    (hU'o.inter ((hW'o.inter (hU'o.preimage hg.continuous)).preimage hh.continuous))
    ⟨ht, hx, by rwa [Set.mem_preimage, hgt]⟩ hh.contDiffOn hinj
    (hW'o.inter (hU'o.preimage hg.continuous)) (by
      ext v
      constructor
      · rintro ⟨t', ⟨ht', hv⟩, rfl⟩
        exact ⟨(hW' _ hv.1).2 (by rw [hU' t' ht']), hv⟩
      · rintro ⟨hv, hvW, hvU⟩
        have e := (hW' v hvW).1 hv
        exact ⟨g v, ⟨hvU, by rw [Set.mem_preimage, e]; exact ⟨hvW, hvU⟩⟩, e⟩)
    hg.continuous.continuousOn fun t' ht' => hU' t' ht'.1
  refine ⟨c, F, hc, hF, fun v => ?_⟩
  rw [← ContinuousLinearMap.coe_coe, ← LinearMap.mem_ker, hker]
  rfl

/-- The relation `E` between positions and points of space, at all parameters. -/
def constantRelation (l : ℕ) (E : Set ((Fin a → ℝ) × (Fin 3 → ℝ))) : Set (Total a 3 l) :=
  {p | (p.1, p.2.1) ∈ E}

variable {J : Cell} {θ : Fin (l + 1) →o Fin (J.dim + 1)} {C : Set (Fin 3 → ℝ)}
  {E : Set ((Fin a → ℝ) × (Fin 3 → ℝ))}

/-- A local equation of a set is one of the relation, if over the intervals of the last direction
the set is invariant under translations of the height up to first order. -/
theorem isRelationAt_constantRelation {p : (Fin a → ℝ) × (Fin 3 → ℝ)}
    {H : (Fin a → ℝ) × (Fin 3 → ℝ) → Fin b → ℝ} (hH : IsLocalEquation E p H) (s : ExtSimplex l)
    (hs : J.InSlab 2 (p.2, ExtSimplex.map θ s) → fderiv ℝ H p (0, Pi.single 2 1) = 0) :
    IsRelationAt J θ (constantRelation l E) (fun e => H (e.1, e.2.1)) (p.1, p.2, s) := by
  let L : Ambient a 3 l →L[ℝ] (Fin a → ℝ) × (Fin 3 → ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  have hd : ∀ u : (Fin a → ℝ) × (Fin 3 → ℝ), fderiv ℝ (fun e : Ambient a 3 l => H (e.1, e.2.1))
      (Total.toAmbient (p.1, p.2, s)) (u.1, u.2, 0) = fderiv ℝ H p u := fun u => by
    have h₁ : HasFDerivAt H (fderiv ℝ H p) (L (Total.toAmbient (p.1, p.2, s))) :=
      ((hH.1.differentiable (by simp)) p).hasFDerivAt
    have h₂ : HasFDerivAt (fun e : Ambient a 3 l => H (e.1, e.2.1)) _ _ :=
      h₁.comp _ L.hasFDerivAt
    rw [h₂.fderiv]
    rfl
  obtain ⟨hsm, hsurj, U, hU, hpU, hEU⟩ := hH
  refine ⟨Filter.Eventually.of_forall fun e => (hsm.comp L.contDiff).contDiffAt, ?_, fun w => ?_,
    fun h w => ?_⟩
  · have hc : Continuous fun q : Total a 3 l => (q.1, q.2.1) :=
      continuous_fst.prodMk (continuous_fst.comp continuous_snd)
    filter_upwards [hc.continuousAt.eventually (hU.mem_nhds hpU)] with q hq
    exact ⟨fun h => (hEU.le ⟨h, hq⟩).1, fun h => (hEU.ge ⟨h, hq⟩).1⟩
  · obtain ⟨u, hu⟩ := hsurj w
    exact ⟨u, (hd u).trans hu⟩
  · obtain ⟨u, hu⟩ := hsurj w
    refine ⟨u - (0, u.2 2 • Pi.single 2 1), by simp, (hd _).trans ?_⟩
    rw [map_sub, hu, show ((0, u.2 2 • Pi.single 2 1) : (Fin a → ℝ) × (Fin 3 → ℝ)) =
      u.2 2 • (0, Pi.single 2 1) by ext <;> simp, map_smul, hs h, smul_zero, sub_zero]

/-- A closed set with bounded positions that is given by equations near each of its points, with
the invariance over the intervals of the last direction, and constant outside of the core, is a
relation with products. -/
theorem isPictureRelation_constantRelation
    (heq : ∀ p ∈ E, ∃ H : (Fin a → ℝ) × (Fin 3 → ℝ) → Fin b → ℝ, IsLocalEquation E p H ∧
      ∀ s, J.InSlab 2 (p.2, s) → fderiv ℝ H p (0, Pi.single 2 1) = 0)
    (hb : Bornology.IsBounded (Prod.fst '' E)) (hE : IsClosed E) (hC : IsClosed C)
    (hcore : ∀ y ∈ boxFamily J.I, J.InSlab 0 y ∨ J.InSlab 1 y → y.1 ∉ C)
    (hconst : ∀ p ∈ E, p.2 ∉ C → ∀ q ∉ C, (p.1, q) ∈ E) :
    IsPictureRelation J θ C (constantRelation l E) b where
  equation p hp := by
    obtain ⟨H, hH, hs⟩ := heq _ hp
    exact ⟨_, isRelationAt_constantRelation hH p.2.2 (hs _)⟩
  bounded := hb.subset (by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, hp, rfl⟩)
  closed := hE.preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  isClosed_core := hC
  core := hcore
  constant p hp h q hq := hconst _ hp h q hq

/-! ### Doubles -/

/-- The reflection of positions in the hyperplane of the coordinate `i`. -/
def reflectPosition (i : Fin a) :
    ((Fin a → ℝ) × (Fin 3 → ℝ)) →L[ℝ] (Fin a → ℝ) × (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => (Function.update p.1 i (-p.1 i), p.2)
      map_add' := fun p q => by
        refine Prod.ext (funext fun j => ?_) rfl
        by_cases h : j = i
        · subst h
          simp [add_comm]
        · simp [h]
      map_smul' := fun c p => by
        refine Prod.ext (funext fun j => ?_) rfl
        by_cases h : j = i
        · subst h
          simp
        · simp [h] }

/-- The reflection changes the sign of the coordinate `i`. -/
theorem reflectPosition_apply (i : Fin a) (p : (Fin a → ℝ) × (Fin 3 → ℝ)) :
    reflectPosition i p = (Function.update p.1 i (-p.1 i), p.2) := rfl

/-- The reflection is an involution. -/
theorem reflectPosition_reflectPosition (i : Fin a) (p : (Fin a → ℝ) × (Fin 3 → ℝ)) :
    reflectPosition i (reflectPosition i p) = p := by
  simp [reflectPosition_apply]

/-- The double along the hyperplane of the coordinate `i` of the part of `M` where this coordinate
is not negative. -/
def doubleAlong (i : Fin a) (M : Set ((Fin a → ℝ) × (Fin 3 → ℝ))) :
    Set ((Fin a → ℝ) × (Fin 3 → ℝ)) :=
  {p | (Function.update p.1 i |p.1 i|, p.2) ∈ M}

/-- The set is symmetric near the hyperplane of the coordinate `i`. -/
def IsSymmetricNear (i : Fin a) (M : Set ((Fin a → ℝ) × (Fin 3 → ℝ))) : Prop :=
  ∃ ε > 0, ∀ p : (Fin a → ℝ) × (Fin 3 → ℝ), |p.1 i| < ε → (reflectPosition i p ∈ M ↔ p ∈ M)

variable {i j : Fin a} {M : Set ((Fin a → ℝ) × (Fin 3 → ℝ))}

/-- The double is symmetric. -/
theorem reflectPosition_mem_doubleAlong {p : (Fin a → ℝ) × (Fin 3 → ℝ)} :
    reflectPosition i p ∈ doubleAlong i M ↔ p ∈ doubleAlong i M := by
  simp [doubleAlong, reflectPosition_apply]

/-- Where the coordinate is not negative the double of a set which is symmetric near the hyperplane
is the set itself. -/
theorem IsSymmetricNear.eventually_mem_iff (h : IsSymmetricNear i M)
    {p : (Fin a → ℝ) × (Fin 3 → ℝ)} (hp : 0 ≤ p.1 i) :
    ∀ᶠ q in 𝓝 p, q ∈ doubleAlong i M ↔ q ∈ M := by
  obtain ⟨ε, hε, h⟩ := h
  have hc : Continuous fun q : (Fin a → ℝ) × (Fin 3 → ℝ) => q.1 i :=
    (continuous_apply i).comp continuous_fst
  filter_upwards [hc.continuousAt.eventually (Ioi_mem_nhds (show p.1 i - ε < p.1 i by linarith))]
    with q hq
  rcases le_or_gt 0 (q.1 i) with h₀ | h₀
  · rw [doubleAlong, Set.mem_ofPred_eq, abs_of_nonneg h₀, Function.update_eq_self]
  · have hq' : p.1 i - ε < q.1 i := hq
    rw [doubleAlong, Set.mem_ofPred_eq, abs_of_neg h₀]
    exact h q (by rw [abs_of_neg h₀]; linarith)

/-- A set that agrees near a point with another one has the same local equations there. -/
theorem isLocalEquation_congr {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {S T : Set V}
    {x : V} {F : V → Fin b → ℝ} (hF : IsLocalEquation S x F) (h : ∀ᶠ y in 𝓝 x, y ∈ T ↔ y ∈ S) :
    IsLocalEquation T x F := by
  obtain ⟨hs, hd, U, hU, hx, hSU⟩ := hF
  obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1 h
  refine ⟨hs, hd, U ∩ W, hU.inter hWo, ⟨hx, hxW⟩, ?_⟩
  rw [← Set.inter_assoc, ← Set.inter_assoc, ← hSU]
  ext y
  exact ⟨fun hy => ⟨⟨(hW y hy.2).1 hy.1.1, hy.1.2⟩, hy.2⟩,
    fun hy => ⟨⟨(hW y hy.2).2 hy.1.1, hy.1.2⟩, hy.2⟩⟩

/-- A local equation after the reflection is one of the reflected set. -/
theorem isLocalEquation_reflect {p : (Fin a → ℝ) × (Fin 3 → ℝ)}
    {F : (Fin a → ℝ) × (Fin 3 → ℝ) → Fin b → ℝ} (hF : IsLocalEquation M (reflectPosition i p) F) :
    IsLocalEquation (reflectPosition i ⁻¹' M) p (F ∘ reflectPosition i) ∧
      ∀ v, fderiv ℝ (F ∘ reflectPosition i) p v =
        fderiv ℝ F (reflectPosition i p) (reflectPosition i v) := by
  obtain ⟨hs, hd, U, hU, hx, hSU⟩ := hF
  have hder : ∀ v, fderiv ℝ (F ∘ reflectPosition i) p v =
      fderiv ℝ F (reflectPosition i p) (reflectPosition i v) := fun v => by
    have h₁ : HasFDerivAt (F ∘ reflectPosition i) _ p :=
      ((hs.differentiable (by simp)) (reflectPosition i p)).hasFDerivAt.comp p
        (reflectPosition i).hasFDerivAt
    rw [h₁.fderiv]
    rfl
  refine ⟨⟨hs.comp (reflectPosition i).contDiff, fun w => ?_, reflectPosition i ⁻¹' U,
    hU.preimage (reflectPosition i).continuous, hx, ?_⟩, hder⟩
  · obtain ⟨v, rfl⟩ := hd w
    exact ⟨reflectPosition i v, by rw [hder, reflectPosition_reflectPosition]⟩
  · rw [← Set.preimage_inter, hSU]
    rfl

/-- The double of a set given by equations is given by equations, if the set is symmetric near the
hyperplane; vectors of space that are tangent stay tangent. -/
theorem IsSymmetricNear.exists_isLocalEquation (h : IsSymmetricNear i M)
    {Q : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop}
    (heq : ∀ p ∈ M, ∃ F : (Fin a → ℝ) × (Fin 3 → ℝ) → Fin b → ℝ, IsLocalEquation M p F ∧
      ∀ v, Q p.2 v → fderiv ℝ F p (0, v) = 0)
    {p : (Fin a → ℝ) × (Fin 3 → ℝ)} (hp : p ∈ doubleAlong i M) :
    ∃ F : (Fin a → ℝ) × (Fin 3 → ℝ) → Fin b → ℝ, IsLocalEquation (doubleAlong i M) p F ∧
      ∀ v, Q p.2 v → fderiv ℝ F p (0, v) = 0 := by
  have key : ∀ q ∈ doubleAlong i M, 0 ≤ q.1 i → ∃ F : (Fin a → ℝ) × (Fin 3 → ℝ) → Fin b → ℝ,
      IsLocalEquation (doubleAlong i M) q F ∧ ∀ v, Q q.2 v → fderiv ℝ F q (0, v) = 0 :=
    fun q hq hq₀ => by
      obtain ⟨F, hF, hv⟩ := heq q ((h.eventually_mem_iff hq₀).self_of_nhds.1 hq)
      exact ⟨F, isLocalEquation_congr hF (h.eventually_mem_iff hq₀), hv⟩
  rcases le_or_gt 0 (p.1 i) with hp₀ | hp₀
  · exact key p hp hp₀
  · obtain ⟨F, hF, hv⟩ := key (reflectPosition i p) (reflectPosition_mem_doubleAlong.2 hp)
      (by simpa [reflectPosition_apply] using hp₀.le)
    obtain ⟨h₁, h₂⟩ := isLocalEquation_reflect hF
    refine ⟨_, isLocalEquation_congr h₁ (Filter.Eventually.of_forall fun y =>
      reflectPosition_mem_doubleAlong.symm), fun v hQ => ?_⟩
    have e : reflectPosition i (0, v) = ((0 : Fin a → ℝ), v) := by simp [reflectPosition_apply]
    rw [h₂, e]
    exact hv v hQ

/-- The double along one hyperplane is symmetric near the others. -/
theorem IsSymmetricNear.doubleAlong (h : IsSymmetricNear i M) (hij : i ≠ j) :
    IsSymmetricNear i (doubleAlong j M) := by
  obtain ⟨ε, hε, h⟩ := h
  refine ⟨ε, hε, fun p hp => ?_⟩
  have hji : j ≠ i := hij.symm
  have := h (Function.update p.1 j |p.1 j|, p.2) (by simpa [hij] using hp)
  rw [reflectPosition_apply] at this
  rw [Supplements.doubleAlong, Set.mem_ofPred_eq, Set.mem_ofPred_eq, reflectPosition_apply,
    ← this]
  simp only [Function.update_of_ne hij, Function.update_of_ne hji]
  rw [Function.update_comm hij]

end Supplements
