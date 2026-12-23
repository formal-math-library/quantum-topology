/-
Vertical tori over an unmatched pair of annuli.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.Manifold3.SeifertIsotopy.CurvePairs.Nonorientable
import Canon.Lemmas.Manifold3.SeifertIsotopy.CurvePairs.Orientable
import Canon.Lemmas.Manifold3.SeifertIsotopy.VerticalCollar
import Canon.Lemmas.NormalSurfaces.SeifertClass.FibreLoop
import Canon.Lemmas.NormalSurfaces.SeifertClass.TubeClasses
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.Assembly
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.CurvePairs.ProjectivePlane
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.CurvePairs.Sphere
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.FibreSubgroup
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.Tori

/-!
# Vertical tori without commensurable groups

Over unmatched annuli of the space of fibres stand two tori of regular fibres. They are injective
on fundamental groups, as the fibre has infinite order and no power of the circles below them
dies, and no conjugates of their groups are commensurable. Commensurability is transitive, so
each torus is matched by one of them at most.

## Main results

* `Manifold3.SeifertIsotopy.AreCommensurable.symm`
* `Manifold3.SeifertIsotopy.AreCommensurable.trans`
* `Manifold3.SeifertIsotopy.exists_isVerticalTorus_not_areCommensurable_of_pair`
* `Manifold3.SeifertIsotopy.exists_isUnmatchedPair`: the bases off the list carry such annuli.
* `Manifold3.SeifertIsotopy.exists_isVerticalTorus_not_areCommensurable`
-/

open Set Function Topology FundamentalGroup NormalSurfaces.SeifertClass
open scoped Manifold

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type} [TopologicalSpace M]

/-- The group of a torus at one point is carried to that at another by the image of a path. -/
theorem range_map_eq_map_range (τ : C(Circle × Circle, M)) {p q : Circle × Circle}
    (η : Path p q) :
    (FundamentalGroup.map τ p).range.map
      (fundamentalGroupMulEquivOfPath (η.map τ.continuous)).toMonoidHom =
      (FundamentalGroup.map τ q).range := by
  ext y
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨_, map_fundamentalGroupMulEquivOfPath τ η g⟩
  · rintro ⟨g, rfl⟩
    obtain ⟨g, rfl⟩ := (fundamentalGroupMulEquivOfPath η).surjective g
    exact ⟨_, ⟨g, rfl⟩, (map_fundamentalGroupMulEquivOfPath τ η g).symm⟩

/-- The images of commensurable subgroups under an isomorphism are commensurable. -/
theorem commensurable_map {G G' : Type*} [Group G] [Group G'] {H K : Subgroup G}
    (e : G ≃* G') (h : Subgroup.Commensurable H K) :
    Subgroup.Commensurable (H.map e.toMonoidHom) (K.map e.toMonoidHom) :=
  ⟨(Subgroup.relIndex_map_map_of_injective _ _ e.injective).trans_ne h.1,
    (Subgroup.relIndex_map_map_of_injective _ _ e.injective).trans_ne h.2⟩

/-- Carrying subgroups along a concatenation. -/
theorem map_mulEquivOfPath_trans {x y z : M} (γ : Path x y) (δ : Path y z)
    (H : Subgroup (FundamentalGroup M x)) :
    (H.map (fundamentalGroupMulEquivOfPath γ).toMonoidHom).map
        (fundamentalGroupMulEquivOfPath δ).toMonoidHom =
      H.map (fundamentalGroupMulEquivOfPath (γ.trans δ)).toMonoidHom := by
  rw [Subgroup.map_map]
  congr 1
  ext g
  exact (fundamentalGroupMulEquivOfPath_trans γ δ g).symm

/-- Commensurability of tori is symmetric. -/
theorem AreCommensurable.symm {τ τ' : C(Circle × Circle, M)} (h : AreCommensurable τ τ') :
    AreCommensurable τ' τ := by
  obtain ⟨p, p', γ, h⟩ := h
  refine ⟨p', p, γ.symm, ?_⟩
  have h' := (commensurable_map (fundamentalGroupMulEquivOfPath γ.symm) h).symm
  rwa [Subgroup.map_map, show ((fundamentalGroupMulEquivOfPath γ.symm).toMonoidHom.comp
      (fundamentalGroupMulEquivOfPath γ).toMonoidHom) = MonoidHom.id _ from
      MonoidHom.ext fun g => fundamentalGroupMulEquivOfPath_symm_apply γ g,
    Subgroup.map_id] at h'

/-- Commensurability of tori is transitive. -/
theorem AreCommensurable.trans {τ τ' τ'' : C(Circle × Circle, M)} (h : AreCommensurable τ τ')
    (h' : AreCommensurable τ' τ'') : AreCommensurable τ τ'' := by
  obtain ⟨p, p', γ, h⟩ := h
  obtain ⟨q, q', δ, h'⟩ := h'
  let η : Path p' q := PathConnectedSpace.somePath _ _
  let ζ : Path (τ' p') (τ'' q') := (η.map τ'.continuous).trans δ
  refine ⟨p, q', γ.trans ζ, ?_⟩
  rw [← map_mulEquivOfPath_trans γ ζ]
  refine (commensurable_map _ h).trans ?_
  rwa [← map_mulEquivOfPath_trans (η.map τ'.continuous) δ, range_map_eq_map_range]

/-- The classes of the torus represent the loops with their winding numbers. -/
theorem representsLoop_torusClass (p : Circle × Circle) (n k : ℤ) :
    RepresentsLoop (torusClass p n k)
      ⟨fun θ : Circle => (θ ^ n, θ ^ k), Torus.continuous_slopeMap n k⟩ := by
  refine (Torus.representsLoop_iff_torusEquiv _ _).2 ?_
  rw [torusEquiv_torusClass, Torus.loopClass_slopeMap]
  rfl

/-- Two loops represented by one class are freely homotopic. -/
theorem homotopic_of_represents {x : M} {g : FundamentalGroup M x} {γ γ' : C(Circle, M)}
    (h : RepresentsLoop g γ) (h' : RepresentsLoop g γ') : γ.Homotopic γ' := by
  obtain ⟨p, l, hg, hp, hl⟩ := representsLoop_iff_exists_homotopic.1 h
  obtain ⟨p', l', hg', hp', hl'⟩ := representsLoop_iff_exists_homotopic.1 h'
  exact hl.symm.trans ((homotopic_of_path_homotopic (Quotient.exact (hg.symm.trans hg'))
    (fun t => (hp t).symm) fun t => (hp' t).symm).trans hl')

/-- Every class of the torus has winding numbers. -/
theorem exists_eq_torusClass {p : Circle × Circle} (g : FundamentalGroup (Circle × Circle) p) :
    ∃ n k : ℤ, g = torusClass p n k :=
  ⟨Multiplicative.toAdd (torusEquiv p.1 p.2 g).1, Multiplicative.toAdd (torusEquiv p.1 p.2 g).2,
    ((torusEquiv p.1 p.2).eq_symm_apply).2 rfl⟩

/-- An injective loop round a regular fibre gives a fibre class. -/
theorem exists_isFibreClass_circle {S : SeifertFibration M} (F : C(Circle, M))
    (hF : Injective F) (hFb : ∀ u, S.fibreMk (F u) = S.fibreMk (F 1))
    (hreg : S.fibreMk (F 1) ∈ S.regularPart) :
    IsFibreClass S (mapOfEq F rfl (Circle.positiveGenerator 1)) := by
  obtain ⟨φ, hφ, -, ⟨b, rfl⟩, hb⟩ := hreg
  obtain ⟨θ, hθ⟩ := (hφ.rel_iff b (F 1)).1 (S.fibreMk_eq_iff.1 hb)
  set a := tubeAct 0 1 θ b
  let G : C(Circle, M) := (NormalSurfaces.SeifertClass.tubeMap hφ).comp (orbit 0 1 a)
  have hGi : Injective G := fun u v h => by
    have h2 := congrArg Prod.snd (hφ.isOpenEmbedding.injective h)
    simpa [orbit, tubeAct] using h2
  have hG1 : G 1 = F 1 := (congrArg φ orbit_one).trans hθ.symm
  let toUniv : C(M, (univ : Set M)) := ⟨fun x => ⟨x, mem_univ x⟩, by fun_prop⟩
  let val : C((univ : Set M), M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hGb : ∀ u, S.fibreMk (G u) = S.fibreMk (F 1) := fun u => by
    rw [← hG1]
    refine S.fibreMk_eq_iff.2 ((hφ.rel_iff _ _).2 ⟨u⁻¹, congrArg φ ?_⟩)
    show orbit 0 1 a 1 = tubeAct 0 1 u⁻¹ (tubeAct 0 1 u a)
    rw [orbit_one, ← tubeAct_mul, inv_mul_cancel, tubeAct_one]
  have key := eq_or_eq_inv_of_fibre_loops (toUniv.comp G) (toUniv.comp F)
    (x₀ := toUniv (F 1)) (congrArg toUniv hG1) rfl
    (fun u v h => hGi (congrArg Subtype.val h)) (fun u v h => hF (congrArg Subtype.val h))
    hGb hFb
  have hG : IsFibreClass S (mapOfEq G hG1 (Circle.positiveGenerator 1)) := by
    refine ⟨0, 1, φ, hφ, a, hθ.symm, Or.inl ?_⟩
    rw [← mapOfEq_orbit]
    exact (mapOfEq_mapOfEq (NormalSurfaces.SeifertClass.tubeMap hφ) _ orbit_one _ _).symm
  have hG' : mapOfEq val (rfl : val (toUniv (F 1)) = F 1)
      (mapOfEq (toUniv.comp G) (congrArg toUniv hG1) (Circle.positiveGenerator 1)) =
      mapOfEq G hG1 (Circle.positiveGenerator 1) :=
    (mapOfEq_mapOfEq _ _ _ _ _).trans (mapOfEq_congr (ContinuousMap.ext fun _ => rfl) _ _ _)
  have hF' : mapOfEq val (rfl : val (toUniv (F 1)) = F 1)
      (mapOfEq (toUniv.comp F) rfl (Circle.positiveGenerator 1)) =
      mapOfEq F rfl (Circle.positiveGenerator 1) :=
    (mapOfEq_mapOfEq _ _ _ _ _).trans (mapOfEq_congr (ContinuousMap.ext fun _ => rfl) _ _ _)
  rcases key with h | h
  · rw [← hF', h, hG']; exact hG
  · rw [← hF', h, map_inv, hG']; exact hG.inv

variable {S : SeifertFibration M}

/-- A loop on a torus over the circle of an annulus lies over a power of that circle. -/
theorem fibreMk_slope {τ : C(Circle × Circle, M)} {e : C(Circle × ℝ, Quotient S.fibres)} {v : ℝ}
    (h : ∀ q, S.fibreMk (τ q) = e (q.1, v)) (n k : ℤ) (z : Circle) :
    S.fibreMk ((τ.comp ⟨fun θ : Circle => (θ ^ n, θ ^ k), Torus.continuous_slopeMap n k⟩) z) =
      annulusLoop e v n z :=
  h _

/-- The torus over the circle of an annulus of an unmatched pair is injective on groups. -/
theorem injective_map_of_pair [PathConnectedSpace M] {e e' : C(Circle × ℝ, Quotient S.fibres)}
    (hP : IsUnmatchedPair S e e' ∨ IsUnmatchedPair S e' e) {τ : C(Circle × Circle, M)}
    (hτi : Injective τ) {v : ℝ} (hτ : ∀ q, S.fibreMk (τ q) = e (q.1, v))
    (hreg : ∀ q, S.fibreMk (τ q) ∈ S.regularPart)
    (hord : ∀ {x : M} {d : FundamentalGroup M x}, IsFibreClass S d → ¬ IsOfFinOrder d)
    (p : Circle × Circle) : Injective (FundamentalGroup.map τ p) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  obtain ⟨n, k, rfl⟩ := exists_eq_torusClass g
  have hnull := (((representsLoop_torusClass p n k).map τ)).eq_one_iff_nullhomotopic.1 hg
  obtain ⟨x, hx⟩ := S.fibreMk_surjective (e' (1, v))
  have hab : (τ.comp ⟨fun θ : Circle => (θ ^ n, θ ^ k), Torus.continuous_slopeMap n k⟩).Homotopic
      (ContinuousMap.const Circle x) := by
    obtain ⟨y, hy⟩ := hnull
    exact hy.trans (ContinuousMap.homotopic_const_iff.2 (PathConnectedSpace.joined y x))
  have hb : ∀ z, S.fibreMk ((ContinuousMap.const Circle x) z) = annulusLoop e' v 0 z :=
    fun z => by simp [hx]
  have hn : n = 0 := by
    rcases hP with hP | hP
    · exact (hP.eq_zero v v n 0 _ _ hab (fibreMk_slope hτ n k) hb).1
    · exact (hP.eq_zero v v 0 n _ _ hab.symm hb (fibreMk_slope hτ n k)).2
  subst hn
  obtain ⟨η⟩ : Nonempty (Path ((1, 1) : Circle × Circle) p) := ⟨PathConnectedSpace.somePath _ _⟩
  have h0 : FundamentalGroup.map τ (1, 1) (torusClass (1, 1) 0 1) ^ k = 1 := by
    rw [← map_zpow, torusClass_zpow, mul_zero, mul_one]
    refine (fundamentalGroupMulEquivOfPath (η.map τ.continuous)).injective ?_
    rw [← map_fundamentalGroupMulEquivOfPath, mulEquivOfPath_torusClass, map_one]
    exact hg
  have hclass : IsFibreClass S (FundamentalGroup.map τ (1, 1) (torusClass (1, 1) 0 1)) := by
    let j : C(Circle, Circle × Circle) := ⟨fun θ => (1, θ), by fun_prop⟩
    have hj : torusClass (1, 1) 0 1 = mapOfEq j rfl (Circle.positiveGenerator 1) := by
      refine (torusEquiv (1 : Circle) (1 : Circle)).injective ?_
      refine (torusEquiv_torusClass ((1, 1) : Circle × Circle) 0 1).trans ?_
      rw [mapOfEq_rfl]
      refine Prod.ext ?_ ?_ <;> refine Eq.symm ?_
      · rw [torusEquiv_fst]
        refine (congrArg _ (map_comp_apply ContinuousMap.fst j 1 _).symm).trans ?_
        refine (Circle.fundamentalGroupEquiv_map (ContinuousMap.fst.comp j) 1 _).trans ?_
        rw [Circle.fundamentalGroupEquiv_positiveGenerator,
          show ContinuousMap.fst.comp j = ContinuousMap.const Circle 1 from rfl,
          Circle.degree_const]
        simp
      · rw [torusEquiv_snd]
        refine (congrArg _ (map_comp_apply ContinuousMap.snd j 1 _).symm).trans ?_
        refine (Circle.fundamentalGroupEquiv_map (ContinuousMap.snd.comp j) 1 _).trans ?_
        rw [Circle.fundamentalGroupEquiv_positiveGenerator,
          show ContinuousMap.snd.comp j = ContinuousMap.id Circle from rfl,
          Circle.degree_id]
        simp
    rw [hj, ← mapOfEq_rfl τ, mapOfEq_mapOfEq τ j rfl rfl]
    exact exists_isFibreClass_circle (τ.comp j)
      (fun a b h => congrArg Prod.snd (hτi h)) (fun u => (hτ (j u)).trans (hτ (j 1)).symm) (hreg _)
  have hk : k = 0 := by
    by_contra hk
    exact hord hclass (isOfFinOrder_iff_zpow_eq_one.2 ⟨k, hk, h0⟩)
  subst hk
  exact ((torusEquiv p.1 p.2).symm.map_eq_one_iff).2 (by simp)

/-- The tori over an unmatched pair are not commensurable. -/
theorem not_areCommensurable_of_pair {e₁ e₂ : C(Circle × ℝ, Quotient S.fibres)}
    (hP : IsUnmatchedPair S e₁ e₂) {τ₁ τ₂ : C(Circle × Circle, M)} {v w : ℝ}
    (h₁ : ∀ q, S.fibreMk (τ₁ q) = e₁ (q.1, v)) (h₂ : ∀ q, S.fibreMk (τ₂ q) = e₂ (q.1, w)) :
    ¬ AreCommensurable τ₁ τ₂ := by
  rintro ⟨p, q, γ, h⟩
  obtain ⟨N, hN, -, hmem⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero h.2
    (show fundamentalGroupMulEquivOfPath γ (FundamentalGroup.map τ₁ p (torusClass p 1 0)) ∈ _ from
      Subgroup.mem_map_of_mem _ ⟨_, rfl⟩)
  obtain ⟨g, hg⟩ := hmem.1
  obtain ⟨m, l, rfl⟩ := exists_eq_torusClass g
  have ha := (representsLoop_mulEquivOfPath_iff γ).2
    ((representsLoop_torusClass p (N : ℤ) 0).map τ₁)
  rw [← map_pow, ← map_pow, ← zpow_natCast, torusClass_zpow, mul_one, mul_zero] at hg
  rw [← hg] at ha
  have hb := (representsLoop_torusClass q m l).map τ₂
  obtain ⟨hn, -⟩ := hP.eq_zero v w N m _ _ (homotopic_of_represents ha hb)
    (fibreMk_slope h₁ _ _) (fibreMk_slope h₂ _ _)
  omega

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] [CompactSpace M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {J : SeifertSymbol}

/-- The torus over a circle of an annulus. -/
theorem exists_torus_over (hS : S.HasInvariants o J) {e : C(Circle × ℝ, Quotient S.fibres)}
    (he : IsOpenEmbedding e) :
    ∃ (τ : C(Circle × Circle, M)) (v : ℝ),
      (∃ c : (Circle × Circle) × ℝ → M, IsOpenEmbedding c ∧ ∀ p, c (p, 0) = τ p) ∧
      Injective τ ∧ (∀ q, S.fibreMk (τ q) = e (q.1, v)) ∧
      (∀ u, (range fun x => τ (u, x)) ∈ S.fibres.classes) ∧
      ∀ q, S.fibreMk (τ q) ∈ S.regularPart := by
  obtain ⟨φ, c, hφ, hc, hreg, hr, hm⟩ := exists_verticalCollar hS he
  refine ⟨⟨fun q => c (q, 0), hc.continuous.comp (by fun_prop)⟩, φ 0, ⟨c, hc, fun p => rfl⟩,
    fun a b h => congrArg Prod.fst (hc.injective h), fun q => hm (q, 0), fun u => ?_,
    fun q => hreg ⟨(q.1, 0), (hm (q, 0)).symm⟩⟩
  refine ⟨c ((u, 1), 0), Subset.antisymm (range_subset_iff.2 fun x => ?_) fun y hy => ?_⟩
  · exact S.fibreMk_eq_iff.1 ((hm ((u, x), 0)).trans (hm ((u, 1), 0)).symm)
  · have hy' : S.fibreMk y = e (u, φ 0) := (S.fibreMk_eq_iff.2 hy).trans (hm _)
    obtain ⟨⟨⟨a, b⟩, s⟩, rfl⟩ : y ∈ range c := hr ▸ ⟨(u, 0), hy'.symm⟩
    obtain ⟨ha, hs⟩ := Prod.ext_iff.1 (he.injective ((hm _).symm.trans hy'))
    obtain rfl : a = u := ha
    obtain rfl : s = 0 := hφ.injective hs
    exact ⟨b, rfl⟩

/-- **A torus that is not commensurable to a given one**, from an unmatched pair. -/
theorem exists_isVerticalTorus_not_areCommensurable_of_pair (hS : S.HasInvariants o J)
    (hord : ∀ {x : M} {d : FundamentalGroup M x}, IsFibreClass S d → ¬ IsOfFinOrder d)
    {e₁ e₂ : C(Circle × ℝ, Quotient S.fibres)} (hP : IsUnmatchedPair S e₁ e₂)
    (τ' : C(Circle × Circle, M)) :
    ∃ τ, IsVerticalTorus S τ ∧ ¬ AreCommensurable τ τ' := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨τ₁, v, hc₁, hi₁, h₁, hf₁, hr₁⟩ := exists_torus_over hS hP.isOpenEmbedding_fst
  obtain ⟨τ₂, w, hc₂, hi₂, h₂, hf₂, hr₂⟩ := exists_torus_over hS hP.isOpenEmbedding_snd
  have hV₁ : IsVerticalTorus S τ₁ :=
    ⟨hc₁, injective_map_of_pair (Or.inl hP) hi₁ h₁ hr₁ hord, hf₁, hr₁⟩
  have hV₂ : IsVerticalTorus S τ₂ :=
    ⟨hc₂, injective_map_of_pair (Or.inr hP) hi₂ h₂ hr₂ hord, hf₂, hr₂⟩
  by_cases h : AreCommensurable τ₁ τ'
  · exact ⟨τ₂, hV₂, fun h' => not_areCommensurable_of_pair hP h₁ h₂ (h.trans h'.symm)⟩
  · exact ⟨τ₁, hV₁, h⟩

omit [CompactSpace M] in
/-- A base that is neither a triangle nor excluded has unmatched annuli. -/
theorem exists_isUnmatchedPair (hS : S.HasInvariants o J) (he : ¬ J.IsIsotopyExcluded)
    (ht : ¬ IsTriangle J) : ∃ e₁ e₂, IsUnmatchedPair S e₁ e₂ := by
  have hM : TopManifold.boundary 3 M = ∅ := TopManifold.boundary_eq_empty_of_chartedSpace
  have := S.t2Space_fibreSpace
  obtain ⟨hcharts⟩ := S.nonempty_chartedSpace_fibreSpace hM
  have : ConnectedSpace (Quotient S.fibres) :=
    S.fibreMk_surjective.connectedSpace S.continuous_fibreMk
  have hplanar : ∀ x : Quotient S.fibres, Surface.IsPlanarAt x := fun x =>
    isPlanarAt_of_charted x
  obtain ⟨hbase, r, V, σ, β, hV, -, -, -, -, hpairs⟩ := hS
  have hcard : Multiset.card J.pairs = r := by simp [hpairs]
  simp only [SeifertSymbol.IsIsotopyExcluded, not_or, not_and] at he
  obtain ⟨he₁, -, he₃, -⟩ := he
  -- tubes of the exceptional fibres
  have hsub : ∀ {k : ℕ} (hk : k ≤ r),
      (Pairwise fun i j : Fin k => Disjoint (range (V (Fin.castLE hk i).succ).toFun)
        (range (V (Fin.castLE hk j).succ).toFun)) ∧
      (Injective fun i : Fin k => S.fibreMk (V (Fin.castLE hk i).succ).centre) ∧
      ∀ i : Fin k, 2 ≤ (V (Fin.castLE hk i).succ).α := fun hk =>
    have hinj : Injective fun i => (Fin.castLE hk i).succ :=
      (Fin.succ_injective _).comp (Fin.castLE_injective hk)
    ⟨fun i j h => hV.1 (hinj.ne h), hV.injective_centre.comp hinj, fun i => hV.2.2.1 _⟩
  by_cases ho : J.orientableBase = true
  · rw [if_pos ho] at hbase
    by_cases hg : J.genus = 0
    · rw [hg] at hbase
      have h4 : 4 ≤ r := by
        have h := he₁ ho hg
        have : Multiset.card J.pairs ≠ 3 := fun h3 => ht ⟨ho, hg, h3⟩
        omega
      obtain ⟨hd, hc, hα⟩ := hsub h4
      exact exists_isUnmatchedPair_sphere hbase hd hc hα
    · obtain ⟨e₁, e₂, h₁, h₂, h⟩ := exists_annuli_of_isOfType hbase hg
      exact ⟨e₁, e₂, isUnmatchedPair_of_base h₁ h₂ h⟩
  · rw [if_neg ho] at hbase
    have ho' : J.orientableBase = false := by simpa using ho
    by_cases hg : 2 ≤ J.genus
    · obtain ⟨e₁, e₂, h₁, h₂, h⟩ := exists_annuli_of_isNonorientableOfGenus hbase hplanar hg
      exact ⟨e₁, e₂, isUnmatchedPair_of_base h₁ h₂ h⟩
    · have hg1 : J.genus = 1 := by
        have := hbase.1
        omega
      rw [hg1] at hbase
      have h2 : 2 ≤ r := by
        have := he₃ ho' hg1
        omega
      obtain ⟨hd, hc, hα⟩ := hsub h2
      exact exists_isUnmatchedPair_projectivePlane hbase hd hc hα

/-- **A vertical torus that is not commensurable to a given torus**, unless the base is a
triangle. -/
theorem exists_isVerticalTorus_not_areCommensurable (hJ : J.IsNormalised)
    (hS : S.HasInvariants o J) (he : ¬ J.IsIsotopyExcluded) (ht : ¬ IsTriangle J)
    (τ' : C(Circle × Circle, M)) :
    ∃ τ, IsVerticalTorus S τ ∧ ¬ AreCommensurable τ τ' := by
  obtain ⟨e₁, e₂, hP⟩ := exists_isUnmatchedPair hS he ht
  have hs : ¬ J.IsSmallBase := fun h => ht ⟨h.1, h.2.1, h.2.2.1⟩
  exact exists_isVerticalTorus_not_areCommensurable_of_pair hS (fun {x d} hd =>
    ((S.fibre_and_base_of_large hJ hS he hs hJ hS he).1 hd hd).1) hP τ'

end Manifold3.SeifertIsotopy

end
