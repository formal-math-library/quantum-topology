/-
The form and the integral of a trivalent graph do not depend on the names of vertices and slots.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Faces.BracketTensor
import Canon.Lemmas.Jacobi.ConfigurationPartition
import Canon.Lemmas.Jacobi.IntegralOverConfigurations
import Canon.Lemmas.Manifold.FormExt
import Canon.Models.FurtherNotions.GraphNamings
import Canon.Lemmas.StatementNotions.AxelrodSinger.SlotNames

/-!
# The integral of a trivalent graph and the names of its vertices and slots

For a kernel that changes sign when its two points are exchanged, as a propagator does, the form of
a graph is the same when its vertices and the slots at each vertex are renamed, and so is its
integral over the configurations.  At a pair of equal points this sign change is asked on vectors
tangent to the diagonal.

## Main results

* `FurtherNotions.GraphNamings.graphForm_renamed`: the form of the graph.
* `FurtherNotions.GraphNamings.isGraphIntegral_of_isIsomorphic`: the integral of the graph.
* `FurtherNotions.GraphNamings.isKernelLoopSum_iff_classes`: formula (39) as a sum over the isomorphism
  classes of graphs with the weights `1 / |Aut Γ|`.
-/

open Module Gauge Jacobi Jacobi.Diagram MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.GraphNamings

variable {m : ℕ} {D D' : Diagram (Fin m) Empty}

/-- A product over the edges of factors that do not depend on the direction of the edge. -/
theorem prod_tailSlots_renamed {e : Equiv.Perm (Fin m × Fin 3)}
    (hD : ∀ h, D'.slotPair (e h) = e (D.slotPair h)) {f : Fin m × Fin 3 → ℝ}
    (hf : ∀ h, f (D.slotPair h) = f h) :
    ∏ h ∈ D'.tailSlots, f (e.symm h) = ∏ h ∈ D.tailSlots, f h := by
  classical
  have htail := StatementNotions.AxelrodSinger.slotPair_mem_tailSlots (m := m)
  have hpair := StatementNotions.AxelrodSinger.slotPair_slotPair (m := m)
  symm
  refine Finset.prod_bij (fun h _ => if e h ∈ D'.tailSlots then e h else e (D.slotPair h))
    (fun h _ => ?_) (fun h hh k hk hhk => ?_) (fun k hk => ?_) fun h _ => ?_
  · split_ifs with hm
    · exact hm
    · rwa [← hD, htail]
  · split_ifs at hhk with h1 h2 h2
    · exact e.injective hhk
    · rw [e.injective hhk, htail] at hh
      exact absurd hk hh
    · rw [← e.injective hhk, htail] at hk
      exact absurd hh hk
    · exact D.slotPair.injective (e.injective hhk)
  · by_cases hm : e.symm k ∈ D.tailSlots
    · exact ⟨e.symm k, hm, by simp [hk]⟩
    · refine ⟨D.slotPair (e.symm k), (htail D _).2 hm, ?_⟩
      rw [if_neg, hpair, e.apply_symm_apply]
      rw [← hD, htail, e.apply_symm_apply]
      exact not_not.2 hk
  · split_ifs with hm
    · rw [e.symm_apply_apply]
    · rw [e.symm_apply_apply, hf]

/-- A renamed graph has as many chosen slots, one on each edge, as the graph. -/
theorem card_tailSlots_renamed {e : Equiv.Perm (Fin m × Fin 3)}
    (hD : ∀ h, D'.slotPair (e h) = e (D.slotPair h)) : D'.tailSlots.card = D.tailSlots.card := by
  have h := prod_tailSlots_renamed hD (f := fun _ => 2) fun _ => rfl
  simp only [Finset.prod_const] at h
  exact Nat.pow_right_injective le_rfl (by exact_mod_cast h)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : PrincipalBundle G M}
  {B : LinearMap.BilinForm ℝ E} {b : Basis (Fin (finrank ℝ E)) ℝ E}
  {L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)} {q : M → P.E}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The form of a graph does not depend on the names of the vertices and of the slots, for a kernel
that changes sign when its two points are exchanged. -/
theorem graphForm_renamed (hcyc : ∀ i j k, structureConstant I (G := G) B b i j k =
    structureConstant I (G := G) B b j k i)
    (hL : ∀ p p' : P.E, P.proj p ≠ P.proj p' →
      ∀ (v : Fin 2 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (ξ ζ : E),
        L p' p (fun i => (v i).swap) ζ ξ = -L p p' v ξ ζ)
    (hL₀ : ∀ (p : P.E) (v w : EuclideanSpace ℝ (Fin 3)) (ξ ζ : E),
      L p p ![(v, v), (w, w)] ζ ξ = -L p p ![(v, v), (w, w)] ξ ζ)
    (hq : ∀ x, P.proj (q x) = x)
    {σ : Equiv.Perm (Fin m)} {τ : Fin m → Equiv.Perm (Fin 3)}
    (hD : ∀ h, D'.slotPair (slotRenaming σ τ h) = slotRenaming σ τ (D.slotPair h))
    {x : Fin m → M} (hx : Function.Injective x) (u : Fin m × Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    graphForm I D' B b L q (fun v => x (σ.symm v))
        (fun a t => slotVector t (fun a => u (σ.symm a.1, a.2)) a) =
      graphForm I D B b L q x fun a t => slotVector t u a := by
  set e : Equiv.Perm (Fin m × Fin 3) := slotRenaming σ τ with hedef
  let f : Equiv.Perm (Fin m × Fin 3) := σ.prodCongr (Equiv.refl _)
  let s : ℝ := ∏ v, ((Equiv.Perm.sign (τ v) : ℤ) : ℝ)
  have hs : s * s = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun v _ => by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
      simp
  have hsign : ((Equiv.Perm.sign e : ℤ) : ℝ) = ((Equiv.Perm.sign f : ℤ) : ℝ) * s := by
    rw [hedef, slotRenaming, Equiv.Perm.sign_mul, Equiv.Perm.sign_prodCongrRight]
    push_cast
    rfl
  unfold graphForm
  refine (Equiv.sum_comp (Equiv.arrowCongr e (Equiv.refl _)) _).symm.trans
    (Finset.sum_congr rfl fun c _ => ?_)
  have h1 : ∏ v : Fin m, structureConstant I (G := G) B b
      (Equiv.arrowCongr e (Equiv.refl _) c (v, 0)) (Equiv.arrowCongr e (Equiv.refl _) c (v, 1))
      (Equiv.arrowCongr e (Equiv.refl _) c (v, 2)) = s *
        ∏ v : Fin m, structureConstant I (G := G) B b (c (v, 0)) (c (v, 1)) (c (v, 2)) := by
    rw [← Finset.prod_mul_distrib, ← Equiv.prod_comp σ]
    refine Finset.prod_congr rfl fun v _ => ?_
    have hsymm : ∀ i, e.symm (σ v, i) = (v, (τ v).symm i) := fun i => by
      rw [Equiv.symm_apply_eq, slotRenaming_apply]
      simp
    have := StatementNotions.AxelrodSinger.structureConstant_perm hcyc (τ v).symm fun i => c (v, i)
    rw [Equiv.Perm.sign_symm] at this
    simpa only [Equiv.arrowCongr_apply, Function.comp_apply, Equiv.coe_refl, id, hsymm] using this
  have h2 : D'.edgeWedge (fun h => kernelComponent L q
        (b (Equiv.arrowCongr e (Equiv.refl _) c h))
        (b (Equiv.arrowCongr e (Equiv.refl _) c (D'.slotPair h)))) (fun v => x (σ.symm v))
        (fun a t => slotVector t (fun a => u (σ.symm a.1, a.2)) a) =
      s * D.edgeWedge
        (fun h => kernelComponent L q (b (c h)) (b (c (D.slotPair h)))) x
        (fun a t => slotVector t u a) := by
    let F : Equiv.Perm (Fin m × Fin 3) → Fin m × Fin 3 → ℝ := fun ρ h =>
      L (q (x h.1)) (q (x (D.slotPair h).1))
        ![(slotVector h.1 u (ρ h), slotVector (D.slotPair h).1 u (ρ h)),
          (slotVector h.1 u (ρ (D.slotPair h)), slotVector (D.slotPair h).1 u (ρ (D.slotPair h)))]
        (b (c h)) (b (c (D.slotPair h)))
    have hF : ∀ ρ h, F ρ (D.slotPair h) = F ρ h := fun ρ h => by
      by_cases hloop : (D.slotPair h).1 = h.1
      · have h1 := hL₀ (q (x h.1)) (slotVector h.1 u (ρ h)) (slotVector h.1 u (ρ (D.slotPair h)))
          (b (c h)) (b (c (D.slotPair h)))
        have h2 := ContinuousAlternatingMap.vec2_eq_neg_swap (V := E →L[ℝ] E →L[ℝ] ℝ)
          (L (q (x h.1)) (q (x h.1))) (slotVector h.1 u (ρ h), slotVector h.1 u (ρ h))
          (slotVector h.1 u (ρ (D.slotPair h)), slotVector h.1 u (ρ (D.slotPair h)))
        simp only [F, StatementNotions.AxelrodSinger.slotPair_slotPair, hloop]
        rw [h2]
        exact neg_eq_iff_eq_neg.2 h1
      have hne : P.proj (q (x h.1)) ≠ P.proj (q (x (D.slotPair h).1)) := by
        rw [hq, hq]
        exact hx.ne (Ne.symm hloop)
      have h1 := hL _ _ hne
        ![(slotVector h.1 u (ρ (D.slotPair h)), slotVector (D.slotPair h).1 u (ρ (D.slotPair h))),
          (slotVector h.1 u (ρ h), slotVector (D.slotPair h).1 u (ρ h))] (b (c h))
        (b (c (D.slotPair h)))
      have h2 := ContinuousAlternatingMap.vec2_eq_neg_swap (V := E →L[ℝ] E →L[ℝ] ℝ)
        (L (q (x h.1)) (q (x (D.slotPair h).1)))
        (slotVector h.1 u (ρ h), slotVector (D.slotPair h).1 u (ρ h))
        (slotVector h.1 u (ρ (D.slotPair h)), slotVector (D.slotPair h).1 u (ρ (D.slotPair h)))
      simp only [F, StatementNotions.AxelrodSinger.slotPair_slotPair]
      rw [h2] at h1
      refine Eq.trans ?_ (h1.trans (neg_neg _))
      congr 3
      funext i
      fin_cases i <;> rfl
    have hvec : ∀ (k : Fin m × Fin 3) (t : Fin m),
        slotVector (σ t) (fun a => u (σ.symm a.1, a.2)) (f k) = slotVector t u k := fun k t => by
      simp [slotVector, f]
    have key : ∀ ρ : Equiv.Perm (Fin m × Fin 3), ∏ h ∈ D'.tailSlots,
        L (q (x (σ.symm h.1))) (q (x (σ.symm (D'.slotPair h).1)))
          ![(slotVector h.1 (fun a => u (σ.symm a.1, a.2)) (f (ρ (e.symm h))),
              slotVector (D'.slotPair h).1 (fun a => u (σ.symm a.1, a.2)) (f (ρ (e.symm h)))),
            (slotVector h.1 (fun a => u (σ.symm a.1, a.2)) (f (ρ (e.symm (D'.slotPair h)))),
              slotVector (D'.slotPair h).1 (fun a => u (σ.symm a.1, a.2))
                (f (ρ (e.symm (D'.slotPair h)))))]
          (b (Equiv.arrowCongr e (Equiv.refl _) c h))
          (b (Equiv.arrowCongr e (Equiv.refl _) c (D'.slotPair h))) =
        ∏ h ∈ D.tailSlots, F ρ h := by
      intro ρ
      refine (Finset.prod_congr rfl fun h _ => ?_).trans (prod_tailSlots_renamed hD (hF ρ))
      obtain ⟨k, rfl⟩ := e.surjective h
      have hfst : ∀ k, (e k).1 = σ k.1 := fun _ => rfl
      simp only [F, hD, hfst, Equiv.symm_apply_apply, hvec, Equiv.arrowCongr_apply,
        Function.comp_apply, Equiv.coe_refl, id]
    unfold edgeWedge
    rw [card_tailSlots_renamed hD, mul_left_comm, Finset.mul_sum _ _ s]
    refine congrArg (HMul.hMul _) (Fintype.sum_equiv ((Equiv.mulLeft f⁻¹).trans (Equiv.mulRight e))
      _ _ fun ρ' => ?_)
    obtain ⟨ρ, rfl⟩ : ∃ ρ, f * ρ * e⁻¹ = ρ' := ⟨f⁻¹ * ρ' * e, by group⟩
    have hρ : (Equiv.mulLeft f⁻¹).trans (Equiv.mulRight e) (f * ρ * e⁻¹) = ρ := by
      simp [mul_assoc]
    have hf : ((Equiv.Perm.sign f : ℤ) : ℝ) * ((Equiv.Perm.sign f : ℤ) : ℝ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
      simp
    have hsg : ((Equiv.Perm.sign (f * ρ * e⁻¹) : ℤ) : ℝ) =
        s * ((Equiv.Perm.sign ρ : ℤ) : ℝ) := by
      rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv]
      push_cast
      rw [hsign]
      linear_combination s * ((Equiv.Perm.sign ρ : ℤ) : ℝ) * hf
    rw [hρ, hsg, ← mul_assoc]
    exact congrArg (HMul.hMul _) (key ρ)
  rw [h1, h2]
  linear_combination (∏ v : Fin m, structureConstant I (G := G) B b (c (v, 0)) (c (v, 1))
    (c (v, 2))) * D.edgeWedge (fun h => kernelComponent L q (b (c h)) (b (c (D.slotPair h)))) x
      (fun a t => slotVector t u a) * hs

/-- The integral over the configurations does not depend on the names of the points. -/
theorem isIntegralOverConfigurations_renamed [T2Space M] [CompactSpace M]
    {o : Manifold.Orientation (𝓡 3) M} {σ : Equiv.Perm (Fin m)}
    {F F' : (Fin m → M) → (Fin m × Fin 3 → EuclideanSpace ℝ (Fin 3)) → ℝ}
    (hF : ∀ x, Function.Injective x → ∀ u,
      F' (fun v => x (σ.symm v)) (fun a => u (σ.symm a.1, a.2)) = F x u) {r : ℝ}
    (h : IsIntegralOverConfigurations o F r) : IsIntegralOverConfigurations o F' r := by
  intro ρ hρ
  let Φ : (Fin m → EuclideanSpace ℝ (Fin 3)) ≃ᵐ (Fin m → EuclideanSpace ℝ (Fin 3)) :=
    MeasurableEquiv.arrowCongr' σ (MeasurableEquiv.refl _)
  have hΦ : MeasurePreserving Φ := volume_preserving_arrowCongr' σ _ (MeasurePreserving.id _)
  let T : (Fin m → M) ≃ (Fin m → M) := σ.arrowCongr (Equiv.refl M)
  have hm : ∀ c : Fin m → M, MeasurableSet (configurationChartDomain c) := fun c =>
    (ConfigurationPartition.isOpen_configurationChartDomain c).measurableSet
  have hdom : ∀ c : Fin m → M,
      Φ ⁻¹' configurationChartDomain (T c) = configurationChartDomain c := fun c => by
    ext y
    refine and_congr ⟨fun h v => ?_, fun h v => h (σ.symm v)⟩ (Function.Injective.of_comp_iff'
      (fun v => (extChartAt (𝓡 3) (c v)).symm (y v)) σ.symm.bijective)
    have := h (σ v)
    simpa [Φ, T, MeasurableEquiv.arrowCongr', Equiv.arrowCongr'] using this
  have hint : ∀ c, ∀ y ∈ configurationChartDomain c,
      weightedIntegrand o F' (fun a b => ρ a b) (T c) (Φ y) =
        weightedIntegrand o F (fun a b => ρ a b) c y := fun c y hy => by
    unfold weightedIntegrand
    rw [← hF _ hy.2]
    refine congrArg₂ HMul.hMul (congrArg₂ HMul.hMul ?_ ?_) rfl
    · exact Equiv.prod_comp σ.symm fun v => ρ (c v) ((extChartAt (𝓡 3) (c v)).symm (y v))
    · exact Equiv.prod_comp σ.symm fun v => Manifold.frameSign
        (o.toFun ((extChartAt (𝓡 3) (c v)).symm (y v))) fun i => configurationChartFrame c
          (fun v => (extChartAt (𝓡 3) (c v)).symm (y v)) (v, Fin.cast finrank_euclideanSpace_fin i)
  obtain ⟨h1, h2⟩ := h ρ hρ
  refine ⟨fun c' => ?_, ?_⟩
  · obtain ⟨c, rfl⟩ := T.surjective c'
    rw [← hΦ.integrableOn_comp_preimage Φ.measurableEmbedding, hdom]
    exact (h1 c).congr_fun (fun y hy => (hint c y hy).symm) (hm c)
  · rw [← h2, ← finsum_comp_equiv T]
    refine finsum_congr fun c => ?_
    rw [← hΦ.setIntegral_preimage_emb Φ.measurableEmbedding, hdom]
    exact setIntegral_congr_fun (hm c) (hint c)

/-- **The integral of a graph is the same for isomorphic graphs**, for a kernel that changes sign
when its two points are exchanged. -/
theorem isGraphIntegral_of_isIsomorphic [T2Space M] [CompactSpace M]
    {o : Manifold.Orientation (𝓡 3) M} (hB : ∀ x y, B x y = B y x)
    (hinv : IsInvariantUnderAdjointAction I G B)
    (hL : ∀ p p' : P.E, P.proj p ≠ P.proj p' →
      ∀ (v : Fin 2 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (ξ ζ : E),
        L p' p (fun i => (v i).swap) ζ ξ = -L p p' v ξ ζ)
    (hL₀ : ∀ (p : P.E) (v w : EuclideanSpace ℝ (Fin 3)) (ξ ζ : E),
      L p p ![(v, v), (w, w)] ζ ξ = -L p p ![(v, v), (w, w)] ξ ζ)
    (hD : IsIsomorphic D D') {r : ℝ} (h : IsGraphIntegral I o D B L r) :
    IsGraphIntegral I o D' B L r := by
  obtain ⟨e, he, hDe⟩ := hD
  obtain ⟨σ, τ, rfl⟩ := mem_renamings_iff.1 he
  refine ⟨h.1, fun b hb q hq => isIntegralOverConfigurations_renamed (σ := σ) (fun x hx u => ?_)
    (h.2 b hb q hq)⟩
  exact graphForm_renamed (Gauge.AxelrodSinger.isBracketTensor_structureConstant hB hinv hb).cycle
    hL hL₀ hq hDe hx u

/-- **Formula (39) over the isomorphism classes**: the sum over the graphs with named vertices and
slots, divided by the number of namings, is `Σ_Γ Z_Γ / |Aut Γ|` over the isomorphism classes of
connected trivalent graphs, for `Z_Γ` the integral of the graph with the sign `(-1)^l`. -/
theorem isKernelLoopSum_iff_classes [T2Space M] [CompactSpace M]
    {o : Manifold.Orientation (𝓡 3) M} (hB : ∀ x y, B x y = B y x)
    (hinv : IsInvariantUnderAdjointAction I G B)
    (hL : ∀ p p' : P.E, P.proj p ≠ P.proj p' →
      ∀ (v : Fin 2 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (ξ ζ : E),
        L p' p (fun i => (v i).swap) ζ ξ = -L p p' v ξ ζ)
    (hL₀ : ∀ (p : P.E) (v w : EuclideanSpace ℝ (Fin 3)) (ξ ζ : E),
      L p p ![(v, v), (w, w)] ζ ξ = -L p p ![(v, v), (w, w)] ξ ζ)
    {l : ℕ} {S : Finset (Diagram (Fin (2 * l)) Empty)} (hS : IsListOfClasses S) (r : ℝ) :
    IsKernelLoopSum I o B L l r ↔ ∃ z : Diagram (Fin (2 * l)) Empty → ℝ,
      (∀ D ∈ S, IsGraphIntegral I o D B L ((-1) ^ l * z D)) ∧
        r = ∑ D ∈ S, z D / automorphismCount D := by
  have hsign : ∀ x : ℝ, (-1) ^ l * ((-1) ^ l * x) = x := fun x => by
    rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨fun D => (-1) ^ l * z D, fun D hD => (hsign (z D)).symm ▸ hz D (hS.1 D hD), ?_⟩
    simp only [mul_div_assoc, ← Finset.mul_sum]
    rw [div_eq_mul_inv, mul_assoc]
    refine congrArg (_ * ·) (finsum_div_namingCount hS fun D hD D' h => ?_)
    have hD' := hz D' (h.connected (hS.1 D hD))
    have hD := isGraphIntegral_of_isIsomorphic hB hinv hL hL₀ h (hz D (hS.1 D hD))
    obtain ⟨b, hb⟩ := hD.1
    choose q hq using P.surjective_proj
    exact (hD'.2 b hb q hq).unique (hD.2 b hb q hq)
  · rintro ⟨z, hz, rfl⟩
    classical
    let rep : Diagram (Fin (2 * l)) Empty → Diagram (Fin (2 * l)) Empty := fun D =>
      if h : D.Connected then (hS.2 D h).choose else D
    have hrep : ∀ D : Diagram (Fin (2 * l)) Empty, D.Connected →
        rep D ∈ S ∧ IsIsomorphic (rep D) D := fun D h => by
      simp only [rep, dif_pos h]
      exact (hS.2 D h).choose_spec.1
    have hself : ∀ D ∈ S, ∀ D', IsIsomorphic D D' → rep D' = D := fun D hD D' h =>
      have hc := h.connected (hS.1 D hD)
      (hS.2 D' hc).unique (hrep D' hc) ⟨hD, h⟩
    have hrefl : ∀ D : Diagram (Fin (2 * l)) Empty, IsIsomorphic D D := fun D =>
      ⟨1, one_mem _, fun _ => rfl⟩
    refine ⟨fun D => (-1) ^ l * z (rep D), fun D h => isGraphIntegral_of_isIsomorphic hB hinv hL hL₀
      (hrep D h).2 (hz _ (hrep D h).1), ?_⟩
    rw [div_eq_mul_inv, mul_assoc, finsum_div_namingCount hS (f := fun D => (-1) ^ l * z (rep D))
      fun D hD D' h => by simp only [hself D hD D' h, hself D hD D (hrefl D)], Finset.mul_sum]
    refine Finset.sum_congr rfl fun D hD => ?_
    rw [mul_div_assoc, hsign, hself D hD D (hrefl D)]

end FurtherNotions.GraphNamings

end
