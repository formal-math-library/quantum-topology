/-
The least generator of an open book has the contact class.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.AloneGenerator
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.GateWindows
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.LeastCycle
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.PageVertex
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.ThinAlone
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.ThinExist
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.WoundFamily
import Canon.Lemmas.FurtherProofs.ContactClass.Assembly.Proofs.ContactElement

/-!
# The least generator has the contact class

On the surface of a surgery on the binding of an open book consider the lower circles and the cores
of a frame.  Their least generator has the classes of the distinguished generators of the contact
structure that the book supports.

## Main results

* `RefinedNotions.OpenBookClass.keepsClasses_of_alone`: generators that are alone.
* `RefinedNotions.OpenBookClass.eq_mk_of_isContactDiagram`: the structure of distinguished generators.
* `RefinedNotions.OpenBookClass.exists_core_mem_last`: the cores meet the page.
* `RefinedNotions.OpenBookClass.keepsClasses_least`: the least generator.
-/

open Set Function HeegaardFloer Manifold3 Manifold3.TunnelFilling FloerAnalysis StatementNotions
open FloerAnalysis.Surgery FloerAnalysis.Surgery.WindingFrame FurtherProofs.ContactClass
open FurtherProofs.ContactClass.BookFrame
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace RefinedNotions.OpenBookClass

section Alone

variable {X : BasedThreeManifold} {s : X.SpinClass} {n n' : FloerVertex X Flavour.hat s}

/-- **Generators that are alone have the same classes.**  Let moves over the integers join two sets
of generators.  Let the second one have no member but the cycle `x'`, and let `x` be a cycle in the
first one that occurs in the boundary of no other generator there. -/
theorem keepsClasses_of_alone {T : Set n.diagram.Generator} {T' : Set n'.diagram.Generator}
    (h : JoinsWindows (fun _ : Unit => {x : n.diagram.spinGenerators s | x.1 ∈ T})
      fun _ => {x : n'.diagram.spinGenerators s | x.1 ∈ T'})
    {x : n.diagram.spinGenerators s} (hx : x.1 ∈ T) {x' : n'.diagram.Generator} (hx' : T' ⊆ {x'})
    (hc : ∀ o : n.diagram.Orientations,
      levelDifferential (orientedCount o n.path) Flavour.hat.levels (hatChain x) = 0)
    (hc' : ∀ (hs : x' ∈ n'.diagram.spinGenerators s) (o : n'.diagram.Orientations),
      levelDifferential (orientedCount o n'.path) Flavour.hat.levels
        (hatChain (⟨x', hs⟩ : n'.diagram.spinGenerators s)) = 0)
    (ha : ∀ (o : n.diagram.Orientations) (z : n.diagram.spinGenerators s), z.1 ∈ T → z ≠ x →
      orientedCount o n.path z x 0 = 0) : KeepsClasses n x.1 n' x' := fun _ => by
  obtain ⟨o⟩ := n.diagram.nonempty_orientations
  obtain ⟨o', e, -, ρ, -, hρ⟩ := h.1 o
  obtain ⟨w, hw⟩ := (hρ ()).1 (hatChain x) ⟨Finsupp.single_mem_supported ℤ 1 hx, hc o⟩
  obtain ⟨-, hwT, hb, -⟩ := (hρ ()).2.2 _ _ hw
  have h0 : w ≠ 0 := by
    rintro rfl
    have h1 := apply_eq_zero_of_mem_boundariesOn (hc o) (ha o) (hb.2 (zero_mem _))
    simp at h1
  obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.2 h0
  have hp' : p.1.1 = x' := hx' (hwT.1 hp)
  have hs : x' ∈ n'.diagram.spinGenerators s := hp' ▸ p.1.2
  have hT' : {x : n'.diagram.spinGenerators s | x.1 ∈ T'} = {⟨x', hs⟩} :=
    eq_singleton_iff_unique_mem.2 ⟨hp' ▸ hwT.1 hp, fun z hz => Subtype.ext (hx' hz)⟩
  obtain ⟨h1, -⟩ := joinsWindows_singleton (κ := Unit) h (i := ()) hx hT' hc (hc' hs) ha
  have h2 : ∀ o : n'.diagram.Orientations, Spans (orientedCount o n'.path)
      {x : n'.diagram.spinGenerators s | x.1 ∈ T'} (hatChain ⟨x', hs⟩) := fun o => by
    rw [hT']
    exact spans_hatChain (hc' hs o)
  refine ⟨hs, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨o, a, ha, rfl⟩
    exact h.1.exists_of_eq (i := ()) h1 h2 o ha
  · rintro _ ⟨o, a, ha, rfl⟩
    exact h.2.exists_of_eq (i := ()) h2 h1 o ha

end Alone

section Frame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {F : WindingFrame S d} {i₀ : Fin d} {A : C(S, Circle)} {c : Fin d → Circle}

/-- In the lower half of the circle the level is negative. -/
theorem coreLevel_neg_of_im_neg {s₀ : ℝ} (hs : s₀ ∈ Ioo 0 π) {u : Circle} (hu : (u : ℂ).im < 0) :
    coreLevel s₀ u < 0 := by
  have h1 := Complex.arg_neg_iff.2 hu
  rw [← Circle.exp_arg u, coreLevel_exp ⟨by linarith [Complex.neg_pi_lt_arg (u : ℂ), hs.2],
    h1.trans hs.1⟩]
  exact h1

/-- A point of the lower circles and the cores at a negative level belongs to the least
generator. -/
theorem eq_of_coreLevel_neg (hA : IsFrameAngle F i₀ A) (hs₀ : F.s₀ < π)
    (hE : ∀ p, A p = Circle.exp F.s₀ → p ∈ range F.long) (hc : IsLeastTuple F A c) {i j : Fin d}
    {u : Circle} (hu : F.core j u ∈ range (F.lower i)) (h0 : coreLevel F.s₀ (A (F.core j u)) < 0) :
    j ≠ F.μ ∧ u = c j := by
  have hπ := Real.pi_pos
  have hj : j ≠ F.μ := by
    rintro rfl
    obtain ⟨h1, -⟩ := coreLevel_mem F.s₀ u
    rw [hA.core_self] at h0
    have h3 := F.core_self_mem_iff.1 hu
    exact hA.notMem_level _ _ ⟨lt_of_le_of_ne h1 fun e =>
      F.level_ne _ h3 (-2) (by rw [← e]; push_cast; ring), h0⟩ h3
  refine ⟨hj, hc.eq_of_im_neg j hj i u hu ?_⟩
  have hcc := (F.isSmoothEmbedding_core j).contMDiff.continuous.comp Circle.exp.continuous
  have hne : ∀ u, A (F.core j u) ≠ Circle.exp F.s₀ := fun u h => by
    obtain ⟨v, hv⟩ := hE _ h
    obtain ⟨r, -, hr⟩ := F.exists_core_eq j u
    exact F.long_notMem_band j (r, 0) v hj (by simp) (hv.trans hr)
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  have h1 := sub_eq_sub_of_exp_eq isPreconnected_univ
    (P := fun s => coreLevel F.s₀ (A (F.core j (Circle.exp s))))
    (Q := fun s => Complex.arg (A (F.core j (Circle.exp s))))
    ((continuousOn_coreLevel_compl F.s₀).comp_continuous (A.continuous.comp hcc)
      fun s => hne _).continuousOn
    (continuous_iff_continuousAt.2 fun s =>
      (Complex.continuousAt_arg (mem_slitPlane_of_ne (hA.core_ne j hj _))).comp
        (f := fun s : ℝ => (A (F.core j (Circle.exp s)) : ℂ)) (continuous_subtype_val.comp
          (A.continuous.comp hcc)).continuousAt).continuousOn
    (fun s _ => (exp_coreLevel _ _).trans (Circle.exp_arg _).symm)
    (mem_univ (Complex.arg (c j))) (mem_univ s)
  have h2 := Complex.arg_neg_iff.2 (hc.im_neg j hj)
  have h3 : coreLevel F.s₀ (A (F.core j (c j))) = Complex.arg (A (F.core j (c j))) := by
    conv_lhs => rw [← Circle.exp_arg (A (F.core j (c j)))]
    exact coreLevel_exp ⟨by linarith [Complex.neg_pi_lt_arg (A (F.core j (c j)) : ℂ)],
      h2.le.trans_lt hA.s₀_mem.1⟩
  rw [Circle.exp_arg, h3, sub_self] at h1
  exact Complex.arg_neg_iff.1 ((sub_nonneg.1 h1.ge).trans_lt h0)

omit [RiemannSurface S] in
/-- The longitude misses circles off the band of the meridian that meet it at one point there. -/
theorem disjoint_long_arc {β : Fin d → Circle → S} {h t : ℝ} (h0 : 0 ≤ h) (ht : h < t)
    (hβ : ∀ u, F.long u ∈ circleSet β → u = Circle.exp h) :
    Disjoint ((fun θ : ℝ => F.long (Circle.exp θ)) '' Icc t (2 * π - t)) (circleSet β) := by
  have hπ := Real.pi_pos
  rw [disjoint_left]
  rintro _ ⟨θ, hθ, rfl⟩ hb
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hβ _ hb)
  have h1 : (0 : ℝ) < m := by
    by_contra h1
    nlinarith [hθ.1]
  have h2 : (1 : ℝ) ≤ m := by exact_mod_cast Int.cast_pos.1 h1
  nlinarith [hθ.2]

/-- **The least generator** is the only one with points at negative levels on all lower circles but
the one at angle `1`. -/
theorem eq_of_forall_coreLevel_neg {X : BasedThreeManifold} {D : AnalyticDiagram X.orientation}
    {ι : S → X.carrier} (hι : Injective ι) (hA : IsFrameAngle F i₀ A) (hs₀ : F.s₀ < π)
    (hE : ∀ p, A p = Circle.exp F.s₀ → p ∈ range F.long) (hc : IsLeastTuple F A c)
    (hlow : (range fun i => range (D.inclusion ∘ D.lower i)) = range fun i => range (ι ∘ F.lower i))
    (hupp : (range fun i => range (D.inclusion ∘ D.upper i)) = range fun i => range (ι ∘ F.core i))
    {v z : D.Generator}
    (hv : ∀ j, ∃ p ∈ SymmetricProductSpace.points v.1, D.inclusion p = ι (F.core j (c j)))
    (hz : ∀ i ≠ i₀, ∃ p ∈ SymmetricProductSpace.points z.1, ∃ q ∈ range (F.lower i),
      D.inclusion p = ι q ∧ coreLevel F.s₀ (A q) < 0) : z = v := by
  obtain ⟨e, he⟩ := hc.isCrossingTuple
  have hμ := hA.perm_apply_eq (fun j _ => he j) hc.im_neg
  have hrange : ∀ (f : Circle → S), range (ι ∘ f) = ι '' range f := fun f => range_comp ι f
  obtain ⟨x, -, hx⟩ := exists_generator (D := D) (i₀ := F.μ) (a := fun i => ι ∘ F.lower (e i))
    (b := fun i => ι ∘ F.core i) (p := fun i => ι (F.core i (c i)))
    (fun i k hik => by
      simp only [hrange]
      exact (disjoint_image_iff hι).2 (F.lower_disjoint (e.injective.ne hik)))
    (fun i k hik => by
      simp only [hrange]
      exact (disjoint_image_iff hι).2 (F.isCurveFamily_core.disjoint hik))
    (hlow.trans (e.surjective.range_comp fun i => range (ι ∘ F.lower i)).symm) hupp
    (fun i => (he i).imp fun u hu => congrArg ι hu) (fun i => ⟨c i, rfl⟩) (by
      rintro _ ⟨⟨u, rfl⟩, w, hw⟩
      have h1 := (hA.eq_one_iff (F.core F.μ w)).2 (hμ ▸ ⟨u, (hι hw).symm⟩)
      rw [hA.core_self] at h1
      rw [mem_singleton_iff, hA.apply_eq_one hc.isCrossingTuple hc.im_neg, ← h1]
      exact hw.symm)
  refine (hx z fun i hi => ?_).trans (hx v fun i _ => hv i).symm
  obtain ⟨p, hp, q, hq, hpq, h0⟩ := hz (e i) fun h => hi (e.injective (h.trans hμ.symm))
  obtain ⟨j, u, hu⟩ : ∃ j u, ι (F.core j u) = D.inclusion p := by
    obtain ⟨r, hr, hrz⟩ := z.2.2
    rw [← hrz, SymmetricProductSpace.mem_points_mk] at hp
    obtain ⟨k, rfl⟩ := hp
    obtain ⟨j, hj⟩ := hupp.le (mem_range_self k)
    obtain ⟨u, hu⟩ := hj.superset ((hr k).imp fun u hu => congrArg D.inclusion hu)
    exact ⟨j, u, hu⟩
  obtain rfl := hι (hu.trans hpq)
  obtain ⟨-, rfl⟩ := eq_of_coreLevel_neg hA hs₀ hE hc hq h0
  obtain rfl : j = i := e.injective (by_contra fun h =>
    disjoint_left.1 (F.lower_disjoint h) (he j) hq)
  exact ⟨p, hp, hu.symm⟩

end Frame

/-- **The structure of the distinguished generators** is that of the fields of the book. -/
theorem eq_mk_of_isContactDiagram {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {n : ℕ}
    {L : Knot.Link (𝓡 3) M n} {ρ : M → ℂ} (hK : IsSupportingOpenBook o α L ρ)
    (hα : IsContactForm o α) {b : ∀ q : M, TangentSpace (𝓡 3) q} (hb : IsBookField L ρ b)
    (hbr : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) b) {w : M}
    {s : Manifold.VectorFieldClass (𝓡 3) M} {v : FloerVertex (reversedBased o w) Flavour.hat s}
    {x : v.diagram.Generator} (hx : IsContactDiagram o α v.diagram x)
    (hs : x ∈ v.diagram.spinGenerators s) : s = Manifold.VectorFieldClass.mk b hbr := by
  obtain ⟨D, x₀, hw, -, hx₀, hs₀⟩ := exists_isContactDiagram_basepoint hα w
  obtain ⟨u, hu, hαu⟩ := exists_field_pos hα
  obtain ⟨n₀, rfl⟩ := exists_vertex_eq hx₀ hw s
  obtain ⟨h1, -⟩ := keepsClasses_of_isContactDiagram hα hx hx₀ hs
  exact ((SpinClass.existsUnique_mem_spinGenerators' n₀.diagram x₀).unique h1
    (hs₀ _ ⟨hα, u, hu, hαu, rfl⟩)).trans (mk_eq_mk_of_isSupportingOpenBook hK hu hbr hαu hb)

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} {B : BookFrame S} {F : WindingFrame B.Surface (B.number + 1)}
  {α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {A : C(B.Surface, Circle)}

/-- The cores but that of the meridian meet the last lower circle, the part of the surface in the
page. -/
theorem exists_core_mem_last (hρ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ (⋃ j, range (K j))ᶜ)
    (hF : B.IsFrame F) (hA : IsFrameAngle F (Fin.last B.number) A)
    (hAρ : ∀ p, (A p : ℂ) = -conj (ρ (B.inclusion p))) {j : Fin (B.number + 1)} (hj : j ≠ F.μ) :
    ∃ u, F.core j u ∈ range (F.lower (Fin.last B.number)) := by
  obtain ⟨δ, σ, hT⟩ := hF.exists_isTubeFrame
  obtain ⟨A₀, hA₀, -, -, hA₀φ⟩ := exists_backAngle B.isPageTunnels hρ
  obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (hT.index_eq ▸ hj)
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ := (hT.level_core i.castSucc).superset ⟨Circle.exp (π / 2), rfl⟩
  rw [upperCircle, Fin.snoc_castSucc] at hu
  have h1 : A (F.core i.castSucc u) = A₀ (B.inclusion (F.core i.castSucc u)) :=
    Circle.ext ((hAρ _).trans (hA₀ _ (B.isCollar.mem_complement _)).symm)
  refine ⟨u, (hA.eq_one_iff _).1 (h1.trans ((congrArg A₀ hu).trans ((hA₀φ _ _).trans ?_)))⟩
  simp [Surgery.sidePoint]

/-- **The least generator has the contact class.** -/
theorem keepsClasses_least [NeZero B.number] (hK : IsSupportingOpenBook X.orientation α K ρ)
    (hF : B.IsFrame F)
    (hA : IsFrameAngle F (Fin.last B.number) A)
    (hAρ : ∀ p, (A p : ℂ) = -conj (ρ (B.inclusion p))) {c : Fin (B.number + 1) → Circle}
    (hc : IsLeastTuple F A c) {k : ℕ} (hk : 2 ≤ k)
    {G : ℝ → X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier} (hG : Manifold.IsCompactlySupportedIsotopy (𝓡 3) G)
    (hw : G 1 (B.inclusion (F.bumpPoint k 1)) = X.basepoint) {s : X.SpinClass}
    {n : FloerVertex (reversedBased X.orientation X.basepoint) Flavour.hat s}
    (hl : n.diagram.lowerBody = G 1 '' tunnelExterior (backTube B.tube) B.tunnel)
    (ha : (range fun i => range (n.diagram.inclusion ∘ n.diagram.lower i)) =
      range fun i => range (G 1 ∘ B.inclusion ∘ F.lower i))
    (hb : (range fun i => range (n.diagram.inclusion ∘ n.diagram.upper i)) =
      range fun i => range (G 1 ∘ B.inclusion ∘ F.core i))
    {v : n.diagram.Generator} (hv : ∀ j, ∃ p ∈ SymmetricProductSpace.points v.1,
      n.diagram.inclusion p = G 1 (B.inclusion (F.core j (c j))))
    {n' : FloerVertex (reversedBased X.orientation X.basepoint) Flavour.hat s}
    {v' : n'.diagram.Generator} (hv' : IsContactDiagram X.orientation α n'.diagram v') :
    KeepsClasses n' v' n v := fun hs => by
  have hα : IsContactForm X.orientation α := by
    obtain ⟨-, -, α', ⟨-, -, A', -, hA', rfl, -⟩, -⟩ := hK
    exact hA' 0
  obtain ⟨T₀, hT₀, hρT⟩ := hK.2.1.2.2
  obtain ⟨b, hbc, hb'⟩ := exists_isBookField hK.2.1.1 hρT
  have hbr := hb'.isRelativeVectorField hbc.continuous
  obtain rfl := eq_mk_of_isContactDiagram hK hα hb' hbr hv' hs
  obtain ⟨σ, hσ⟩ := hF.exists_isBandAngle (fun x hx => (hK.2.1.1 x hx).1.contMDiffWithinAt) hAρ
  have hs₀ : F.s₀ ∈ Ioo 0 π := ⟨hA.s₀_mem.1, by
    rw [hF.s₀_eq]
    exact B.isUpperBands.angle_mem.2⟩
  have hE : ∀ p, A p = Circle.exp F.s₀ → p ∈ range F.long := fun p => (hσ.eq_long_iff p).1
  -- the basepoint
  obtain ⟨ht, -⟩ := bumpPoint_height (n := k) (j := 1) hk
  have ht1 : |returnHeight k ((1 : ℕ) + 1 / 2)| < 1 := by
    rw [abs_of_pos (by linarith [ht.1])]
    linarith [ht.2]
  have hwl : F.bumpPoint k 1 ∈ range F.long := ⟨_, F.isRadius.apply_exp _ ht1⟩
  have hwn := F.bumpPoint_notMem (n := k) (j := 1) hk
  have hwL : ∀ i, F.bumpPoint k 1 ∉ range (F.lower i) := fun i h =>
    hwn (.inl (.inl (mem_iUnion.2 ⟨i, h⟩)))
  have hwC : F.bumpPoint k 1 ∉ upperArcs ρ B.inclusion B.band := fun h => by
    obtain ⟨j, u, hu⟩ := mem_iUnion.1 h.2
    exact hwn (.inr (mem_iUnion.2 ⟨j.castSucc, u, by
      rw [WindingFrame.core, graphCircle_zero_congr (hF.band_zero j.castSucc), hu]⟩))
  -- the thin family, wound below the page
  obtain ⟨Θ⟩ := nonempty_thinCircles hF hwC hwL
  obtain ⟨V, T, h, x, t, τ, P, r, hV⟩ := Θ.exists_isThinFamily hF
  have hV₀ : ∀ s : ℝ, V (Fin.last B.number) (Circle.exp s) = F.band F.μ (s, 1 / 64) := fun s => by
    rw [hV.last_eq]
    exact Manifold.circleDescent_exp ((F.isBand F.μ).periodic_graph fun _ => rfl) s
  have hwV : ∀ i, F.bumpPoint k 1 ∉ range (V i) := fun i h => by
    induction i using Fin.lastCases with
    | cast i => exact disjoint_left.1 (hV.disjoint_long i) h hwl
    | last =>
      obtain ⟨u, hu⟩ := h
      obtain ⟨s, rfl⟩ := Circle.exp_surjective u
      rw [hV₀] at hu
      have h1 : 1 / 64 = returnHeight k ((1 : ℕ) + 1 / 2) :=
        ((F.isBand F.μ).injective (s, 1 / 64) (F.s₀, _) (by norm_num [abs_lt]) ht1 hu).1
      linarith [ht.1]
  obtain ⟨D, hDx, -, -, hDt⟩ := hV.exists_isotopy_hasTips hF hwl (by simpa [circleSet] using hwV)
    (U := {p | 0 < (A p : ℂ).im ∧ ∀ i, p ∉ range (F.lower i)})
    ((isOpen_lt continuous_const (Complex.continuous_im.comp
      (continuous_subtype_val.comp A.continuous))).and (by
        simp only [← mem_compl_iff, ofPred_forall]
        exact isOpen_iInter_of_finite fun i => (isCompact_range
          (F.lower_isSmoothEmbedding i).contMDiff.continuous).isClosed.isOpen_compl))
    ⟨by
      rw [(hσ.eq_long_iff _).2 hwl, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
      exact Real.sin_pos_of_mem_Ioo hs₀, hwL⟩ 1
  have hDl : ∀ u, D.map 1 (F.long u) = F.long u := fun u =>
    D.map_eq_self 1 _ (.inl (pageAngle_notMem hF hAρ (r := F.s₀ - 2 * π)
      ⟨le_rfl, by linarith [hs₀.2, Real.pi_pos]⟩ (by
        rw [(hσ.eq_long_iff _).2 (mem_range_self u), Circle.exp_sub, Circle.exp_two_pi, div_one])))
  have hDw : D.map 1 (F.bumpPoint k 1) = F.bumpPoint k 1 := by
    obtain ⟨u, hu⟩ := hwl
    rw [← hu, hDl]
  have hwD : F.bumpPoint k 1 ∉ circleSet F.lower ∪ circleSet fun i => D.map 1 ∘ V i := by
    rintro (h | h)
    · exact hwn (.inl (.inl h))
    · obtain ⟨i, u, hu⟩ := mem_iUnion.1 h
      exact hwV i ⟨u, (D.map 1).injective (hu.trans hDw.symm)⟩
  -- its vertex
  obtain ⟨m, y, hm₁, hm₂, hm₃, hy, hy', ⟨hys, hspan⟩, hkeep⟩ :=
    exists_discVertex hK hb' hbr hF hA hAρ hV.toIsDiscFamily D hDx hk
      (isAdmissibleDiagram_moved hF hV.toIsDiscFamily D hDx hwD one_pos
        (hDt.mono fun p hp h => (mem_iUnion.1 h).elim hp.2)) hG hw
  have hD := (isComplexHeegaardDiagram_moved hF hV.toIsDiscFamily D hDx hwD).map_diffeomorph (G 1)
    ((-X.orientation).preserves_of_diffeomorph_family G hG.1 hG.2.1 1)
  -- the disc of the meridian
  obtain ⟨E, hE', -, -, hEμ⟩ := (hF.isComplexHeegaardDiagram_core (w := F.bumpPoint k 1)
    fun h => hwn (h.elim (fun h => .inl (.inl h)) .inr)).isPointed.upper_bounds F.μ
  -- the two families miss the longitude off the band of the meridian
  have hlV : ∀ u, F.long u ∈ circleSet (fun i => D.map 1 ∘ V i) → u = Circle.exp (1 / 64) := by
    intro u hu
    obtain ⟨i, v, hv⟩ := mem_iUnion.1 hu
    have hv' : V i v = F.long u := (D.map 1).injective (hv.trans (hDl u).symm)
    induction i using Fin.lastCases with
    | cast i => exact (disjoint_left.1 (hV.disjoint_long i) ⟨v, hv'⟩ ⟨u, rfl⟩).elim
    | last =>
      obtain ⟨r, rfl⟩ := Circle.exp_surjective v
      rw [hV₀] at hv'
      exact (F.eq_of_long_eq (p := (r, 1 / 64)) (by norm_num [abs_lt]) hv'.symm).1
  have hlC : ∀ u, F.long u ∈ circleSet F.core → u = Circle.exp 0 := by
    intro u hu
    obtain ⟨j, v, hv⟩ := mem_iUnion.1 hu
    obtain ⟨r, rfl⟩ := Circle.exp_surjective v
    rw [F.core_exp] at hv
    obtain rfl : j = F.μ := by_contra fun hj => F.long_notMem_band j (r, 0) u hj (by simp) hv.symm
    exact (F.eq_of_long_eq (p := (r, 0)) (by simp) hv.symm).1
  -- the two generators are alone
  refine (hkeep n' v' hv').trans (keepsClasses_of_alone (n := m) (n' := n)
    (T := {x | ∀ i ≠ Fin.last B.number, ∃ p ∈ SymmetricProductSpace.points x.1,
      ∃ q ∈ range (F.lower i), m.diagram.inclusion p = G 1 (B.inclusion q) ∧
        coreLevel F.s₀ (A q) < 0})
    (T' := {x | ∀ i ≠ Fin.last B.number, ∃ p ∈ SymmetricProductSpace.points x.1,
      ∃ q ∈ range (F.lower i), n.diagram.inclusion p = G 1 (B.inclusion q) ∧
        coreLevel F.s₀ (A q) < 0})
    (joinsWindows_of_isFrameAngle hA hσ.eq_long_iff (by linarith [ht.1]) (abs_lt.1 ht1).2 hc
      (fun j => exists_core_mem_last (fun x hx => (hK.2.1.1 x hx).1.contMDiffWithinAt) hF hA hAρ)
      (E := ⟨G 1 ∘ E, (G 1).continuous.comp hE'.continuous⟩)
      (fun x s h => congrArg (G 1) (hEμ x s h)) hw
      (hm₁ ▸ hD) hm₂ hm₃ (disjoint_long_arc (by norm_num) (by linarith [ht.1]) hlV)
      (hl.trans hm₁.symm) ha hb (disjoint_long_arc le_rfl (by linarith [ht.1]) hlC)) (x := ⟨y, hys⟩)
    (fun i hi => ?_) (fun z hz => eq_of_forall_coreLevel_neg
      (X := reversedBased X.orientation X.basepoint) (D := n.diagram) (ι := G 1 ∘ B.inclusion)
      ((G 1).injective.comp B.injective_inclusion) hA hs₀.2 hE hc ha hb (z := z) hv hz)
    hspan (levelDifferential_least_eq_zero hF hA hc hk hG hw hl ha hb hv)
    fun o z hz _ => hV.orientedCount_eq_zero hF (fun x hx => (hK.2.1.1 x hx).1.contMDiffWithinAt) hA
      hAρ D hDx hwl hwL hwV one_pos hDt (Y := reversedBased X.orientation X.basepoint) (n := m)
      (ι := G 1 ∘ B.inclusion) (hm₁ ▸ hD) hw hm₂ hm₃ (y := z) (fun i => ?_) hz o) hs
  · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hi
    obtain ⟨hj, p, hp, hpj⟩ := hy j
    exact ⟨p, hp, _, (hV.strip_lower_iff j).self_of_nhds.2 (by norm_num), hpj,
      coreLevel_neg_of_im_neg hs₀ hj⟩
  · induction i using Fin.lastCases with
    | cast j =>
      rw [hV.apply_middle]
      exact (hy j).2
    | last =>
      rw [hV.last.2.1, Circle.exp_two_pi, ← Circle.exp_zero, hV₀]
      exact hy'

end RefinedNotions.OpenBookClass

end
