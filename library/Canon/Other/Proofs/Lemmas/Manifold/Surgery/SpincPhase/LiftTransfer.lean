import Canon.Other.Proofs.Lemmas.Manifold.Link.LinkingHom
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SpincPhase.CoreLoops
import Canon.Other.Proofs.Manifold.Surgery.SpincPhase

/-!
# Lifts of a class carried to another presentation

A combination of linking numbers in the space of one presentation, read in the space of another,
is a combination of the linking numbers with the other link and with the carried cores. Its
coefficients at the link lift the same class, and small loops at the cores relate them to the
coefficients it came from.

## Main results

* `Canon.SpatialFramedLink.IsMeridianLift.apply_loop`
* `Canon.SpatialFramedLink.exists_transferred_lifts`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon

open SphereThree

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M}

namespace Link.IsSurgeryGluing

variable {L L' : Link} {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M} {τ' : Fin L'.numComponents → ℝ × ℂ → E3}
  {ψ' : SphereThree → M} {σ' : Fin L'.numComponents → ℝ × ℂ → M}

/-- Carried cores are off the link. -/
lemma coresLink_notMem (g : L.IsSurgeryGluing o τ ψ σ) (g' : L'.IsSurgeryGluing o τ' ψ' σ')
    (hd : ∀ i t, σ' i (t, 0) ∈ exteriorDomain ψ σ) (i : Fin L'.numComponents) (t : ℝ) :
    (g.coresLink g' hd).curve i t ∉ L.image :=
  (g.exteriorCoord_spec (hd i _)).1

/-- Off the link and the carried cores the first gluing has coordinates. -/
lemma mem_exteriorDomain_of_notMem (g : L.IsSurgeryGluing o τ ψ σ)
    (g' : L'.IsSurgeryGluing o τ' ψ' σ') (hN : ψ' northPole = ψ northPole)
    (hd' : ∀ l t, σ l (t, 0) ∈ exteriorDomain ψ' σ') {x : E3} (hx : x ∉ L'.image)
    (hxK : x ∉ (g'.coresLink g hd').image) : ψ' (toSphereThree x) ∈ exteriorDomain ψ σ := by
  rintro (h | h)
  · exact g'.apply_mem_exteriorDomain hx (mem_insert_iff.2 (.inl (h.trans hN.symm)))
  · obtain ⟨l, t, ht⟩ := mem_iUnion.1 h
    refine hxK (mem_iUnion.2 ⟨l, -tubeSign (τ l) * t, ?_⟩)
    show g'.exteriorCoord (σ l (-tubeSign (τ l) * (-tubeSign (τ l) * t), 0)) = x
    rw [show -tubeSign (τ l) * (-tubeSign (τ l) * t) = t by
      rcases (g.tubes.tubeSign_mul_tripleProduct_pos l (0, 0)).1 with e | e <;> simp [e],
      show σ l (t, 0) = ψ' (toSphereThree x) from ht, g'.exteriorCoord_apply hx]

end Link.IsSurgeryGluing

namespace SpatialFramedLink

variable {F : SpatialFramedLink} {τ : Fin F.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M}
  {σ : Fin F.numComponents → ℝ × ℂ → M}
  {c : singularHomology 1 M →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} {a : Fin F.numComponents → ℂ}

/-- The exterior map on the complement of the link in space. -/
def exteriorInSpace (g : F.toLink.IsSurgeryGluing o τ ψ σ) :
    C(↥F.toLink.complement, M) :=
  ⟨fun x => ψ (toSphereThree x), continuous_iff_continuousAt.2 fun x =>
    (g.isLocalDiffeomorphAt_exterior x.2).contMDiffAt.continuousAt.comp
      continuousAt_subtype_val⟩

/-- The class on a loop off the link is the combination of the lifts by its linking numbers. -/
theorem IsMeridianLift.apply_loop (ha : F.IsMeridianLift ψ c a)
    (g : F.toLink.IsSurgeryGluing o τ ψ σ) (l : C(Circle, ↥F.toLink.complement))
    {γ : ℝ → E3} (hγ : ∀ i, AreDisjointLoops γ (F.curve i))
    (hl : ∀ t : ℝ, (l (Circle.exp (2 * π * t)) : E3) = γ t) :
    c (loopHomologyClass ((exteriorInSpace g).comp l)) =
      QuotientAddGroup.mk (∑ i, Canon.linkingNumber (hγ i) • a i) := by
  choose μ hμ _ using fun i => g.tubes.exists_circle_meridian i
  rw [← singularHomologyMap_loopHomologyClass, ← AddMonoidHom.comp_apply,
    F.toLink.map_loopHomologyClass_eq_sum_linkingNumber _ hμ l hγ hl,
    show QuotientAddGroup.mk (∑ i, Canon.linkingNumber (hγ i) • a i) =
      ∑ i, Canon.linkingNumber (hγ i) •
        (QuotientAddGroup.mk (a i) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) from
      (map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 : ℂ))) _ _).trans
        (Finset.sum_congr rfl fun i _ =>
          map_zsmul (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 : ℂ))) _ _)]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  rw [AddMonoidHom.comp_apply, singularHomologyMap_loopHomologyClass]
  exact (ha i (μ i) _ (hμ i) fun z => rfl).symm

/-- Values on one meridian of each component give lifts on all. -/
theorem isMeridianLift_of_apply (g : F.toLink.IsSurgeryGluing o τ ψ σ)
    {μ : Fin F.numComponents → C(Circle, ↥F.toLink.complement)}
    (hμ : ∀ i, IsMeridianLoop (standardOrientation 3) F.toLink.image (F.curve i) univ (μ i))
    (h : ∀ i, QuotientAddGroup.mk (a i) = c (loopHomologyClass ((exteriorInSpace g).comp (μ i)))) :
    F.IsMeridianLift ψ c a := fun i γ γ' hγ hγ' => by
  classical
  have hd := F.toLink.areDisjointLoops_of_isMeridianLoop hγ
  let γc : C(Circle, ↥F.toLink.complement) := γ
  have e : γ' = (exteriorInSpace g).comp γc := ContinuousMap.ext hγ'
  rw [e, ← singularHomologyMap_loopHomologyClass, ← AddMonoidHom.comp_apply,
    F.toLink.map_loopHomologyClass_eq_sum_linkingNumber _ hμ γc hd fun _ => rfl,
    Finset.sum_eq_single i (fun j _ hji => by
      rw [F.toLink.linkingNumber_isMeridianLoop hγ j (hd j), if_neg hji]; exact zero_zsmul _)
      (by simp),
    F.toLink.linkingNumber_isMeridianLoop hγ i (hd i), if_pos rfl, one_smul, h,
    AddMonoidHom.comp_apply, singularHomologyMap_loopHomologyClass]

variable {F' : SpatialFramedLink} {τ' : Fin F'.numComponents → ℝ × ℂ → E3}
  {ψ' : SphereThree → M} {σ' : Fin F'.numComponents → ℝ × ℂ → M}

/-- Lifts on one presentation give lifts on another with the values of their combination of
linking numbers: twice the integers `m` at the carried cores, minus themselves on the longitudes
of these, none on the longitudes of the other link. -/
theorem exists_transferred_lifts (g : F.toLink.IsSurgeryGluing o τ ψ σ)
    (g' : F'.toLink.IsSurgeryGluing o τ' ψ' σ') (hN : ψ' northPole = ψ northPole)
    (hd : ∀ i t, σ' i (t, 0) ∈ exteriorDomain ψ σ) (hd' : ∀ l t, σ l (t, 0) ∈ exteriorDomain ψ' σ')
    (hF : F.toLink.HasTubeFramings τ F.framingNumber)
    (hF' : F'.toLink.HasTubeFramings τ' F'.framingNumber) (ha : F.IsMeridianLift ψ c a)
    {m : Fin F.numComponents → ℤ} (hm : ∀ l, ∑ i, (F.linkingMatrix l i : ℂ) * a i = 2 * m l)
    {δ : ℝ} (hδ : 0 < δ) (hin : ∀ l t (z : ℂ), ‖z‖ ≤ δ → σ l (t, z) ∈ exteriorDomain ψ' σ')
    (hT : (g'.coresLink g hd').IsOpenTubeFamily fun l p => g'.coreMap g l (p.1, squeeze δ p.2))
    (hX : ∀ (l : Fin F.numComponents) j,
      AreDisjointLoops ((g'.coresLink g hd').curve l) (F'.curve j)) :
    ∃ a'' : Fin F'.numComponents → ℂ, F'.IsMeridianLift ψ' c a'' ∧
      (∀ j, ∑ i, (F'.linkingMatrix j i : ℂ) * a'' i +
        ∑ l, (Canon.linkingNumber (hX l j) : ℂ) * (2 * m l) = 0) ∧
      (∀ l, ∑ j, (Canon.linkingNumber (hX l j) : ℂ) * a'' j +
        ∑ i, (hT.framedTubes.linkingMatrix l i : ℂ) * (2 * m i) = -a l) ∧
      (∀ (j : Fin F'.numComponents)
        (hK : ∀ i, AreDisjointLoops ((g.coresLink g' hd).curve j) (F.curve i)),
        ∑ i, (Canon.linkingNumber (hK i) : ℂ) * a i = -a'' j) ∧
      ∀ (γ : ℝ → E3), ContDiff ℝ 1 γ → Periodic γ 1 →
        ∀ (hγL : ∀ j, AreDisjointLoops γ (F'.curve j))
        (hγK : ∀ l : Fin F.numComponents, AreDisjointLoops γ ((g'.coresLink g hd').curve l))
        (hγP : ∀ i, AreDisjointLoops (fun t => g.exteriorCoord (ψ' (toSphereThree (γ t))))
          (F.curve i)),
        ∑ i, (Canon.linkingNumber (hγP i) : ℂ) * a i =
          ∑ j, (Canon.linkingNumber (hγL j) : ℂ) * a'' j +
            ∑ l, (Canon.linkingNumber (hγK l) : ℂ) * (2 * m l) := by
  classical
  set K := g'.coresLink g hd' with hKdef
  set T : Fin F.numComponents → ℝ × ℂ → E3 := fun l p => g'.coreMap g l (p.1, squeeze δ p.2)
  have hKm : ∀ l t, K.curve l t ∉ F'.toLink.image := g'.coresLink_notMem g hd'
  -- the change of coordinates off the link and the carried cores
  let Q := F'.toLink.withLocus K hKm
  have hQ : ∀ {x}, x ∈ Q.complement → x ∉ F'.toLink.image ∧ x ∉ K.image := fun hx =>
    ⟨fun h => hx ((Link.mem_image_withLocus _).2 (.inl h)),
      fun h => hx ((Link.mem_image_withLocus _).2 (.inr h))⟩
  have hdom : ∀ {x}, x ∈ Q.complement → ψ' (toSphereThree x) ∈ exteriorDomain ψ σ := fun hx =>
    g.mem_exteriorDomain_of_notMem g' hN hd' (hQ hx).1 (hQ hx).2
  let Φ : C(↥Q.complement, ↥F.toLink.complement) :=
    ⟨fun x => ⟨g.exteriorCoord (ψ' (toSphereThree x)), (g.exteriorCoord_spec (hdom x.2)).1⟩,
      (continuous_iff_continuousAt.2 fun x => ContinuousAt.comp (g := g.exteriorCoord)
        (g.exteriorCoord_spec (hdom x.2)).2.2.1.contMDiffAt.continuousAt
        ((g'.isLocalDiffeomorphAt_exterior (hQ x.2).1).contMDiffAt.continuousAt.comp
          continuousAt_subtype_val)).subtype_mk _⟩
  obtain ⟨k, hk⟩ := Q.exists_eq_sum_linkingNumber_smul
    ((F.toLink.linkingHom a).comp (singularHomologyMap 1 Φ))
  let a'' : Fin F'.numComponents → ℂ := fun j => k (Fin.castAdd K.numComponents j)
  let b : Fin F.numComponents → ℂ := fun l => k (Fin.natAdd F'.numComponents l)
  have hmem : ∀ {x}, x ∉ F'.toLink.image → x ∉ K.image → x ∈ Q.complement := fun h1 h2 h =>
    ((Link.mem_image_withLocus _).1 h).elim h1 h2
  -- loops read in the space of the first presentation
  have carried : ∀ {γ : ℝ → E3}, ContDiff ℝ 1 γ → Periodic γ 1 →
      (∀ t, γ t ∉ F'.toLink.image) → (∀ t, γ t ∉ K.image) →
      ∀ i, AreDisjointLoops (fun t => g.exteriorCoord (ψ' (toSphereThree (γ t)))) (F.curve i) :=
    fun {γ} hs hp h1 h2 i =>
      { contDiff_left := contDiff_iff_contDiffAt.2 fun t => by
          have hf : ContDiffAt ℝ ∞ (g.exteriorCoord ∘ ψ' ∘ toSphereThree) (γ t) :=
            contMDiffAt_iff_contDiffAt.1 (((g'.isLocalDiffeomorphAt_exterior (h1 t)).comp _ _
              (g.exteriorCoord_spec (hdom (hmem (h1 t) (h2 t)))).2.2.1).contMDiffAt)
          exact (hf.of_le (by simp)).comp t hs.contDiffAt
        contDiff_right := (F.smooth i).of_le (by simp)
        periodic_left := fun t => by simp only [hp t]
        periodic_right := F.periodic i
        apply_ne := fun t s e => (g.exteriorCoord_spec (hdom (hmem (h1 t) (h2 t)))).1
          (mem_iUnion.2 ⟨i, s, e.symm⟩) }
  have formula : ∀ (γ : ℝ → E3), ContDiff ℝ 1 γ → Periodic γ 1 →
      ∀ (hγL : ∀ j, AreDisjointLoops γ (F'.curve j))
      (hγK : ∀ l : Fin F.numComponents, AreDisjointLoops γ (K.curve l))
      (hγP : ∀ i, AreDisjointLoops (fun t => g.exteriorCoord (ψ' (toSphereThree (γ t))))
        (F.curve i)),
      ∑ i, (Canon.linkingNumber (hγP i) : ℂ) * a i =
          ∑ j, (Canon.linkingNumber (hγL j) : ℂ) * a'' j +
            ∑ l, (Canon.linkingNumber (hγK l) : ℂ) * b l := by
    intro γ hs hp hγL hγK hγP
    obtain ⟨l, hl⟩ := exists_circleLoop (S := Q.complement) hs.continuous hp fun t =>
      hmem (fun h => by
        obtain ⟨j, u, hu⟩ := mem_iUnion.1 h
        exact (hγL j).apply_ne t u hu.symm) fun h => by
        obtain ⟨i, u, hu⟩ := mem_iUnion.1 h
        exact (hγK i).apply_ne t u hu.symm
    have hγQ : ∀ i, AreDisjointLoops γ (Q.curve i) := Fin.addCases
      (fun i => by rw [Link.withLocus_curve_castAdd]; exact hγL i)
      fun i => by rw [Link.withLocus_curve_natAdd]; exact hγK i
    have e := hk l γ hγQ hl
    rw [AddMonoidHom.comp_apply, singularHomologyMap_loopHomologyClass,
      F.toLink.linkingHom_loopHomologyClass a (Φ.comp l) hγP fun t => by
        show g.exteriorCoord _ = _
        rw [hl]] at e
    simp only [zsmul_eq_mul] at e
    rw [e]
    refine (Fin.sum_univ_add _).trans (congrArg₂ _ ?_ ?_) <;>
      refine Finset.sum_congr rfl fun i _ => ?_
    · congr 2; congr 1; exact Link.withLocus_curve_castAdd _ i
    · congr 2; congr 1; exact Link.withLocus_curve_natAdd _ i
  -- the thin tubes of the other link
  obtain ⟨δ', hδ', -, hin', hT'⟩ :=
    g.exists_coresTube g' hd (A := ∅) isClosed_empty fun _ _ => id
  set ρ : ℝ := δ * (√2)⁻¹
  set ρ' : ℝ := δ' * (√2)⁻¹
  have hρ : 0 < ρ := by positivity
  have hρ' : 0 < ρ' := by positivity
  have hsq : squeeze δ (1 : ℂ) = (ρ : ℂ) := by
    have := squeeze_unitPoint hδ 0; rwa [unitPoint_zero, mul_one] at this
  have hsq' : squeeze δ' (1 : ℂ) = (ρ' : ℂ) := by
    have := squeeze_unitPoint hδ' 0; rwa [unitPoint_zero, mul_one] at this
  have hρδ' : ρ' ≤ δ' := by
    have h := (norm_squeeze_lt hδ' (1 : ℂ)).le
    rwa [hsq', Complex.norm_real, Real.norm_of_nonneg hρ'.le] at h
  have hK0 : ∀ j u, F'.curve j u ∉ K.image := fun j u h => by
    obtain ⟨l, t, ht⟩ := mem_iUnion.1 h
    exact hKm l t (mem_iUnion.2 ⟨j, u, ht.symm⟩)
  have hS := g'.tubes.shrink (δ := fun _ => δ') fun _ => hδ'
  have hS' : ∀ j u (z : ℂ), τ' j (u, squeeze δ' z) ∉ K.image := fun j u z h => by
    rcases eq_or_ne z 0 with rfl | hz
    · exact hK0 j u (by rwa [squeeze_zero, g'.tubes.core] at h)
    · obtain ⟨r, b', hr, e⟩ : ∃ r b' : ℝ, 0 < r ∧ squeeze δ' z = (r : ℂ) * unitPoint b' :=
        exists_eq_mul_unitPoint fun e => hz (squeeze_injective (e.trans (squeeze_zero δ').symm))
      obtain ⟨l, t, ht⟩ := mem_iUnion.1 h
      have e' : σ' j (b', (r : ℂ) * unitPoint u) = σ l (-tubeSign (τ l) * t, 0) := by
        rw [g'.gluing j b' u r hr, ← e, ← ht]
        exact (g'.exteriorCoord_spec (hd' l _)).2.1
      have hn := (norm_squeeze_lt hδ' z).le
      rw [e] at hn
      have h5 := (hin' j b' ((r : ℂ) * unitPoint u) (by
        rwa [norm_mul, norm_unitPoint] at hn ⊢)).1
      rw [e'] at h5
      exact h5 (mem_insert_of_mem _ (mem_iUnion.2 ⟨l, _, rfl⟩))
  have hTL : ∀ l p, T l p ∉ F'.toLink.image := fun l p =>
    (g'.exteriorCoord_spec (hin l _ _ (norm_squeeze_lt hδ p.2).le)).1
  have hgP : ∀ {x : E3}, x ∉ F.toLink.image → g.exteriorCoord (ψ (toSphereThree x)) = x :=
    fun hx => g.exteriorCoord_apply hx
  -- the carried meridian of a carried core is a longitude
  have hθT : ∀ l (x u : ℝ), g.exteriorCoord (ψ' (toSphereThree (T l (x, unitPoint u)))) =
      τ l (u, (ρ : ℂ) * unitPoint (-tubeSign (τ l) * x)) := fun l x u => by
    have hr : ‖(ρ : ℂ) * unitPoint u‖ ≤ δ := by
      rw [← squeeze_unitPoint hδ]
      exact (norm_squeeze_lt hδ _).le
    show g.exteriorCoord (ψ' (toSphereThree (g'.coreMap g l (x, squeeze δ (unitPoint u))))) = _
    rw [squeeze_unitPoint hδ, Link.IsSurgeryGluing.coreMap,
      (g'.exteriorCoord_spec (hin l _ _ hr)).2.1, g.gluing l _ u ρ hρ]
    exact hgP (g.tubes.apply_notMem_image _
      (mul_ne_zero (Complex.ofReal_ne_zero.2 hρ.ne') (unitPoint_ne_zero _)))
  have hθτ : ∀ j (u x : ℝ), g.exteriorCoord (ψ' (toSphereThree
      (τ' j (u, (ρ' : ℂ) * unitPoint (-tubeSign (τ' j) * x))))) =
        g.coreMap g' j (x, squeeze δ' (unitPoint u)) := fun j u x => by
    rw [squeeze_unitPoint hδ', g.coreMap_apply_mul_unitPoint g' j x u hρ']
  -- loops on the tubes
  have hTsm : ∀ l (f : ℝ → ℝ × ℂ), ContDiff ℝ ∞ f → ContDiff ℝ 1 fun t => T l (f t) :=
    fun l f hf => ((hT.smooth l).comp hf).of_le (by simp)
  have hτsm : ∀ j (f : ℝ → ℝ × ℂ), ContDiff ℝ ∞ f →
      ContDiff ℝ 1 fun t => τ' j ((f t).1, squeeze δ' (f t).2) :=
    fun j f hf => ((hS.smooth j).comp hf).of_le (by simp)
  have hdisj : ∀ {γ : ℝ → E3}, ContDiff ℝ 1 γ → Periodic γ 1 → ∀ (G : Link),
      (∀ t, γ t ∉ G.image) → ∀ i, AreDisjointLoops γ (G.curve i) := fun hs hp G h i =>
    ⟨hs, (G.smooth i).of_le (by simp), hp, G.periodic i,
      fun t u e => h t (mem_iUnion.2 ⟨i, u, e.symm⟩)⟩
  have hper : ∀ c : ℝ, c = 1 ∨ c = -1 → Periodic (fun t => unitPoint (c * t)) 1 := by
    rintro c (rfl | rfl) t
    · simp only [one_mul, unitPoint_periodic t]
    · simp only [show (-1 : ℝ) * (t + 1) = -1 * t - 1 by ring, unitPoint_periodic.sub_eq]
  have hneg : ∀ c : ℝ, c = 1 ∨ c = -1 → -c = 1 ∨ -c = -1 := by
    rintro c (rfl | rfl) <;> simp
  -- the coefficient at a carried core
  have hb : ∀ l, b l = 2 * m l := fun l => by
    let γ : ℝ → E3 := fun t => T l (0, unitPoint t)
    have hs : ContDiff ℝ 1 γ := hTsm l _ (contDiff_const.prodMk contDiff_unitPoint)
    have hp : Periodic γ 1 := fun t => by simp only [γ, unitPoint_periodic t]
    have hoK : ∀ t, γ t ∉ K.image := fun t => hT.apply_notMem_image 0 (unitPoint_ne_zero _)
    have hP := carried hs hp (fun t => hTL l _) hoK
    have e := formula γ hs hp (hdisj hs hp _ fun t => hTL l _) (hdisj hs hp _ hoK) hP
    have hl : ∀ i, Canon.linkingNumber (hP i) = F.linkingMatrix l i := fun i => by
      have hd : AreDisjointLoops (fun t => τ l (t, (ρ : ℂ))) (F.curve i) := by
        refine hdisj (((g.tubes.smooth l).comp (contDiff_id.prodMk contDiff_const)).of_le (by simp))
          (fun t => g.tubes.periodic l t _) F.toLink (fun t => ?_) i
        exact g.tubes.apply_notMem_image t (Complex.ofReal_ne_zero.2 hρ.ne')
      rw [← linkingNumber_longitude_of_pos hF l i hρ hd.symm, linkingNumber_comm hd]
      congr 1
      funext t
      simp only [γ, hθT, mul_zero, unitPoint_zero, mul_one]
    obtain ⟨μ, hμ, hμt⟩ := hT.exists_circle_meridian l
    rw [g'.tubeSign_coresTube g (hd' l 0) hδ] at hμt
    simp only [one_mul] at hμt
    simp only [hl, hm] at e
    rw [Finset.sum_eq_zero (fun j _ => ?_), zero_add,
      Finset.sum_eq_single l (fun i _ hil => ?_) (by simp)] at e
    · rw [K.linkingNumber_isMeridianLoop (γ := μ) hμ l
        ((funext hμt : (fun t => (μ _ : E3)) = γ) ▸ hdisj hs hp _ hoK l) |> fun h =>
          (show Canon.linkingNumber (hdisj hs hp K hoK l) = 1 from
            (by convert h.trans (if_pos rfl) using 2; funext t; exact (hμt t).symm))] at e
      simpa using e.symm
    · rw [show Canon.linkingNumber (hdisj hs hp K hoK i) = 0 from by
        have hd := hdisj hs hp K hoK i
        rw [show γ = fun t => (μ (Circle.exp (2 * π * t)) : E3) from funext fun t => (hμt t).symm]
          at hd
        convert (K.linkingNumber_isMeridianLoop hμ i hd).trans (if_neg hil) using 2
        funext t; exact (hμt t).symm, Int.cast_zero, zero_mul]
    · have hd0 := hdisj hs hp F'.toLink (fun t => hTL l _) j
      rw [show Canon.linkingNumber hd0 = 0 from by
        have hd1 : AreDisjointLoops (fun t => T l (0, unitPoint (1 * t))) (F'.curve j) := by
          simpa using hd0
        convert hT.linkingNumber_circle_eq_zero l (Or.inl rfl) hd1 (fun z _ u e =>
          hTL l _ (mem_iUnion.2 ⟨j, u, e.symm⟩)) using 2
        funext t; simp [γ]; rfl, Int.cast_zero, zero_mul]
  have hbv : b = fun l => 2 * (m l : ℂ) := funext hb
  simp only [hbv] at formula
  -- the coefficient on the circle of a disc of the other link, run in a sense
  have hside : ∀ (j : Fin F'.numComponents) (c : ℤ), (c = 1 ∨ c = -1) →
      ∀ (hP : ∀ i, AreDisjointLoops (fun t => g.coreMap g' j ((c : ℝ) * t, squeeze δ' 1))
        (F.curve i)),
        ∑ i, (Canon.linkingNumber (hP i) : ℂ) * a i = -(c : ℂ) * a'' j := fun j c hc hP => by
    have hcR : (c : ℝ) = 1 ∨ (c : ℝ) = -1 := by rcases hc with rfl | rfl <;> simp
    have hs' := (g'.tubes.tubeSign_mul_tripleProduct_pos j (0, 0)).1
    set s := tubeSign (τ' j) with hsdef
    have hcs : -s * c = 1 ∨ -s * c = -1 := by
      rcases hs' with h | h <;> rcases hcR with h' | h' <;> simp [h, h']
    let γ : ℝ → E3 := fun t => τ' j (0, squeeze δ' (unitPoint (-s * c * t)))
    have hs : ContDiff ℝ 1 γ :=
      hτsm j (fun t => (0, unitPoint (-s * c * t)))
        (contDiff_const.prodMk (contDiff_unitPoint.comp (contDiff_const.mul contDiff_id)))
    have hp : Periodic γ 1 := fun t => congrArg (fun z => τ' j (0, squeeze δ' z)) (hper _ hcs t)
    have hoL : ∀ t, γ t ∉ F'.toLink.image := fun t =>
      hS.apply_notMem_image 0 (unitPoint_ne_zero _)
    have hPγ := carried hs hp hoL fun t => hS' j 0 _
    have e := formula γ hs hp (hdisj hs hp _ hoL) (hdisj hs hp _ fun t => hS' j 0 _) hPγ
    have hθ : (fun t => g.exteriorCoord (ψ' (toSphereThree (γ t)))) =
        fun t => g.coreMap g' j ((c : ℝ) * t, squeeze δ' 1) := funext fun t => by
      have := hθτ j 0 ((c : ℝ) * t)
      rw [unitPoint_zero, ← mul_assoc] at this
      rw [← this]
      simp only [γ, squeeze_unitPoint hδ', hsdef]
      rfl
    rw [show (∑ i, (Canon.linkingNumber (hP i) : ℂ) * a i) =
      ∑ i, (Canon.linkingNumber (hPγ i) : ℂ) * a i by
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 2; congr 1; exact hθ.symm, e]
    obtain ⟨μ, hμ, hμt⟩ := hS.exists_circle_meridian j
    rw [g'.tubes.tubeSign_shrink j hδ', ← hsdef] at hμt
    have hμd := F'.toLink.areDisjointLoops_of_isMeridianLoop hμ
    have hlL : ∀ i, Canon.linkingNumber (hdisj hs hp F'.toLink hoL i) =
        -c * if i = j then 1 else 0 := fun i => by
      have hc' : -c = 1 ∨ -c = -1 := by rcases hc with rfl | rfl <;> simp
      have e' : (fun t : ℝ => (μ (Circle.exp (2 * π * (((-c : ℤ) : ℝ) * t))) : E3)) = γ := by
        funext t
        rw [hμt]
        show τ' j (0, squeeze δ' _) = τ' j (0, squeeze δ' _)
        congr 4
        push_cast
        ring
      have h2 : AreDisjointLoops (fun t : ℝ =>
          (μ (Circle.exp (2 * π * (((-c : ℤ) : ℝ) * t))) : E3)) (F'.curve i) := by
        rw [e']; exact hdisj hs hp _ hoL i
      rw [← F'.toLink.linkingNumber_isMeridianLoop hμ i (hμd i),
        ← linkingNumber_comp_sense hc' (hμd i) h2]
      congr 1; exact e'.symm
    have hlK : ∀ l, Canon.linkingNumber
        (hdisj hs hp K (fun t => hS' j 0 _) l) = 0 := fun l =>
      hS.linkingNumber_circle_eq_zero j (s := -s * c) hcs
        (hdisj hs hp K (fun t => hS' j 0 _) l) fun z _ u e =>
          hS' j 0 z (mem_iUnion.2 ⟨l, u, e.symm⟩)
    rw [Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin F.numComponents))) fun l _ =>
      mul_eq_zero_of_left (by exact_mod_cast hlK l) _, add_zero]
    simp only [hlL]
    rw [Finset.sum_eq_single j (fun i _ hij => by simp [hij]) (by simp)]
    simp
  refine ⟨a'', ?_, fun j => ?_, fun l => ?_, fun j hK => ?_, formula⟩
  · -- lifts
    choose μ hμ hμt using fun j => hS.exists_circle_meridian j
    refine isMeridianLift_of_apply g' hμ fun j => ?_
    have hmμ : ∀ z, (μ j z : E3) ∈ Q.complement := fun z => hmem (μ j z).2 (by
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
      rw [show θ = 2 * π * (θ / (2 * π)) by field_simp, hμt]
      exact hS' j 0 _)
    let μQ : C(Circle, ↥Q.complement) :=
      ⟨fun z => ⟨μ j z, hmμ z⟩, (continuous_subtype_val.comp (μ j).continuous).subtype_mk _⟩
    have e1 : (exteriorInSpace g).comp (Φ.comp μQ) = (exteriorInSpace g').comp (μ j) :=
      ContinuousMap.ext fun z => (g.exteriorCoord_spec (hdom (hmμ z))).2.1
    have hd1 : ∀ i, AreDisjointLoops
        (fun t => g.coreMap g' j (((-1 : ℤ) : ℝ) * t, squeeze δ' 1)) (F.curve i) :=
      hdisj (((hT'.smooth j).comp ((contDiff_const.mul contDiff_id).prodMk contDiff_const)).of_le
          (by simp))
        (fun t => by
          show g.coreMap g' j (((-1 : ℤ) : ℝ) * (t + 1), _) = _
          rw [Int.cast_neg, Int.cast_one]
          have := hT'.periodic j (-1 * (t + 1)) 1
          rw [show (-1 : ℝ) * (t + 1) + 1 = -1 * t by ring] at this
          exact this.symm)
        _ fun t => (g.exteriorCoord_spec (hin' j _ _ (norm_squeeze_lt hδ' _).le).1).1
    have hl : ∀ t : ℝ, ((Φ.comp μQ) (Circle.exp (2 * π * t)) : E3) =
        g.coreMap g' j (((-1 : ℤ) : ℝ) * t, squeeze δ' 1) := fun t => by
      show g.exteriorCoord (ψ' (toSphereThree (μ j _).1)) = _
      have := hθτ j 0 (((-1 : ℤ) : ℝ) * t)
      rw [unitPoint_zero] at this
      rw [hμt, g'.tubes.tubeSign_shrink j hδ', ← this]
      show g.exteriorCoord (ψ' (toSphereThree (τ' j (0, squeeze δ' _)))) = _
      rw [squeeze_unitPoint hδ']
      congr 6
      push_cast
      ring
    rw [← e1, ha.apply_loop g (Φ.comp μQ) hd1 hl]
    simp only [zsmul_eq_mul]
    rw [hside j (-1) (.inr rfl) hd1]
    push_cast
    simp
  · -- the longitude of the other link
    let γ : ℝ → E3 := fun t => τ' j (t, squeeze δ' 1)
    have hs : ContDiff ℝ 1 γ := hτsm j (fun t => (t, 1)) (contDiff_id.prodMk contDiff_const)
    have hp : Periodic γ 1 := fun t => hS.periodic j t 1
    have hoL : ∀ t, γ t ∉ F'.toLink.image := fun t => hS.apply_notMem_image t one_ne_zero
    have hP := carried hs hp hoL fun t => hS' j t _
    have e := formula γ hs hp (hdisj hs hp _ hoL) (hdisj hs hp _ fun t => hS' j t _) hP
    have h0 : ∀ i, Canon.linkingNumber (hP i) = 0 := fun i => by
      have eθ : (fun t => g.exteriorCoord (ψ' (toSphereThree (γ t)))) =
          fun t => g.coreMap g' j (0, squeeze δ' (unitPoint (1 * t))) := funext fun t => by
        rw [one_mul, ← hθτ j t 0, mul_zero, unitPoint_zero, mul_one, ← hsq']
      have hd1 := hP i
      rw [eθ] at hd1
      rw [← hT'.linkingNumber_circle_eq_zero j (Or.inl rfl) hd1 fun z _ u e =>
        (g.exteriorCoord_spec (hin' j _ _ (norm_squeeze_lt hδ' z).le).1).1
          (mem_iUnion.2 ⟨i, u, e.symm⟩)]
      congr 1
    simp only [h0, Int.cast_zero, zero_mul, Finset.sum_const_zero] at e
    refine Eq.trans ?_ e.symm
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hd1 := (hdisj hs hp F'.toLink hoL i).symm
      have hγe : γ = fun t => τ' j (t, (ρ' : ℂ)) := funext fun t => by simp only [γ, hsq']
      rw [hγe] at hd1
      rw [← linkingNumber_longitude_of_pos hF' j i hρ' hd1]
      congr 2
      rw [← linkingNumber_comm (hdisj hs hp F'.toLink hoL i)]
      congr 1
      exact hγe.symm
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [hS.linkingNumber_longitude_eq j (hX l j).symm (hdisj hs hp K (fun t => hS' j t _) l)
        fun x _ t u e => hS' j t _ (mem_iUnion.2 ⟨l, u, e.symm⟩), linkingNumber_comm]
  · -- the longitude of a carried core
    let γ : ℝ → E3 := fun t => T l (t, 1)
    have hs : ContDiff ℝ 1 γ := hTsm l _ (contDiff_id.prodMk contDiff_const)
    have hp : Periodic γ 1 := fun t => hT.periodic l t 1
    have hoK : ∀ t, γ t ∉ K.image := fun t => hT.apply_notMem_image t one_ne_zero
    have hP := carried hs hp (fun t => hTL l _) hoK
    have e := formula γ hs hp (hdisj hs hp _ fun t => hTL l _) (hdisj hs hp _ hoK) hP
    obtain ⟨μ, hμ, hμt⟩ := (g.tubes.shrink (δ := fun _ => δ) fun _ => hδ).exists_circle_meridian l
    rw [g.tubes.tubeSign_shrink l hδ] at hμt
    have hμd := F.toLink.areDisjointLoops_of_isMeridianLoop hμ
    have hl : ∀ i, Canon.linkingNumber (hP i) = -(if i = l then 1 else 0) := fun i => by
      have eθ : (fun t => g.exteriorCoord (ψ' (toSphereThree (γ t)))) =
          fun t : ℝ => (μ (Circle.exp (2 * π * (((-1 : ℤ) : ℝ) * t))) : E3) := funext fun t => by
        rw [hμt]
        show g.exteriorCoord (ψ' (toSphereThree (T l (t, 1)))) = τ l (0, squeeze δ _)
        rw [← unitPoint_zero, hθT, squeeze_unitPoint hδ]
        congr 4
        push_cast
        ring
      have h2 := hP i
      rw [eθ] at h2
      rw [← F.toLink.linkingNumber_isMeridianLoop hμ i (hμd i), ← neg_one_mul,
        ← linkingNumber_comp_sense (Or.inr rfl) (hμd i) h2]
      congr 1
    simp only [hl] at e
    rw [Finset.sum_eq_single l (fun i _ hil => by simp [hil]) (by simp)] at e
    refine Eq.trans ?_ (e.symm.trans (by simp))
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [hT.linkingNumber_longitude_eq l (hX l j) (hdisj hs hp F'.toLink (fun t => hTL l _) j)
        fun x _ t u e => hTL l _ (mem_iUnion.2 ⟨j, u, e.symm⟩)]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← linkingNumber_longitude hT.hasTubeFramings_framedTubes l i
        (hdisj hs hp K hoK i)]
      rfl
  · -- the carried core of the other link
    let γ : ℝ → E3 := fun t => g.coreMap g' j (t, squeeze δ' 1)
    have hd1 : ∀ i, AreDisjointLoops (fun t => g.coreMap g' j (((1 : ℤ) : ℝ) * t, squeeze δ' 1))
        (F.curve i) := by
      simp only [Int.cast_one, one_mul]
      exact hdisj ((hT'.smooth j).comp (contDiff_id.prodMk contDiff_const) |>.of_le (by simp))
        (fun t => hT'.periodic j t 1) _
        fun t => (g.exteriorCoord_spec (hin' j _ _ (norm_squeeze_lt hδ' _).le).1).1
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
      ((hside j 1 (.inl rfl) hd1).trans (by simp))
    congr 2
    have hl' := hd1 i
    simp only [Int.cast_one, one_mul] at hl'
    rw [← hT'.linkingNumber_longitude_eq j (hK i) hl' fun x _ t u e =>
      (g.exteriorCoord_spec (hin' j _ _ (norm_squeeze_lt hδ' _).le).1).1
        (mem_iUnion.2 ⟨i, u, e.symm⟩)]
    congr 1
    funext t
    simp

end SpatialFramedLink

end Canon

end
