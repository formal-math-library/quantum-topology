/-
The weights at a transversal point of two gluing maps.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.AutCounts
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.GluingPoint
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.GluingWeights.Loop

/-!
# Weights at a point with two nodes

Where the weights are the orders of the automorphism groups of the curves glued, the weights at a
point over a curve with two nodes satisfy `wY wZ = wX wP` once every automorphism of the curve
moves the branches of the first node as one fixing those of the second does; this holds when one
of the two gluings separates, and when both together cut the curve in two pieces one of which has
a mark, and at two loops met once.  No automorphism exchanges the nodes, as the fibre product
near the point has two nodes.

## Main results

* `StableMappingClass.Recon.map_gluedPairs_ne`: the two maps join different nodes.
* `StableMappingClass.Recon.weight_mul_weight_eq_of_agree`: the orders agree.
* `StableMappingClass.Recon.weight_mul_weight_eq_of_separating`,
  `StableMappingClass.Recon.weight_mul_weight_eq_of_cross`,
  `StableMappingClass.Recon.weight_mul_weight_eq_of_loop`: when the condition holds.
-/

open Set Filter Topology Function
open StableMappingClass.Moduli

universe u

noncomputable section

namespace StableMappingClass.Recon

variable {g n : ℕ}

variable {X Y P Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P]
  [TopologicalSpace Z] {dX dP m : ℕ} {eY : Y ≃ₜ StableNodalCurve.Moduli g n}
  {wX : X → ℕ} {chartX : X → OrbifoldChart dX X} {wP : P → ℕ}
  {chartP : P → OrbifoldChart dP P} {wZ : Z → ℕ} {chartZ : Z → OrbifoldChart m Z}
  {f : C(X, Y)} {p : C(P, Y)} {q : C(Z, X)} {η : C(Z, P)}

/-- A point of a presentation stands for pieces of each curve at its value. -/
theorem GluingPresentation.exists_isGluingVia (F : GluingPresentation eY wX chartX f) {x : X}
    {C : StableNodalCurve g n} (hC : eY (f x) = StableNodalCurve.Moduli.mk C) :
    ∃ (Cs : ∀ v, StableNodalCurve (F.gs v) (F.ns v)) (i : ∀ v, (Cs v).carrier → C.carrier),
      F.point (fun v => StableNodalCurve.Moduli.mk (Cs v)) = x ∧
        IsGluingVia C Cs F.joins F.leg i := by
  obtain ⟨C', Cs, hC', hCs⟩ := F.exists_eq x
  obtain ⟨i, hi⟩ := isGluing_iff_exists_isGluingVia.1 (isGluing_of_isomorphic hC'
    (mk_eq_mk_iff.1 (((F.apply_eq C' Cs hC').symm.trans (by rw [hCs])).trans hC)))
  exact ⟨Cs, i, hCs, hi⟩

/-- A node off the nodes of the pieces is the joined one. -/
private theorem eq_of_notMem_range {ι : Type} {gs ns : ι → ℕ} {C : StableNodalCurve g n}
    {Cs : ∀ v, StableNodalCurve (gs v) (ns v)} {joins : Set (Sym2 (Σ v, Fin (ns v)))}
    {leg : Fin n → Σ v, Fin (ns v)} {i : ∀ v, (Cs v).carrier → C.carrier}
    (hI : IsGluingVia C Cs joins leg i) {a' : Fin C.nodes}
    (hsing : gluedPairs Cs joins i = {s((C.node a').1, (C.node a').2)})
    {κ : (Σ v, Fin (Cs v).nodes) → Fin C.nodes}
    (hκ : ∀ v j, s((C.node (κ ⟨v, j⟩)).1, (C.node (κ ⟨v, j⟩)).2) =
      Sym2.map (i v) s(((Cs v).node j).1, ((Cs v).node j).2))
    {k : Fin C.nodes} (hk : k ∉ range κ) : k = a' := by
  rcases hI.mem_gluedPairs_or (z := s((C.node k).1, (C.node k).2)) ⟨k, rfl⟩ with
    h | ⟨v, _, ⟨j, rfl⟩, hv⟩
  · rw [hsing, mem_singleton_iff] at h
    exact nodePair_injective C h
  · exact absurd ⟨_, nodePair_injective C ((hκ v j).trans hv)⟩ hk

/-- **No automorphism carries the node joined by one map to that joined by the other** when near
the point the fibre product has two nodes. -/
theorem map_gluedPairs_ne (hg : 2 < 2 * g + n) (F : GluingPresentation eY wX chartX f)
    (G : GluingPresentation eY wP chartP p) (hF : F.joins.ncard = 1) {x : X} {y : P}
    (hfib : ∀ᶠ w : X × P in 𝓝 (x, y), f w.1 = p w.2 → 2 ≤ moduliNodes (eY (f w.1)))
    {C : StableNodalCurve g n} (hN : C.nodes = 2)
    {Cs : ∀ v, StableNodalCurve (F.gs v) (F.ns v)} {iF : ∀ v, (Cs v).carrier → C.carrier}
    {Ds : ∀ v, StableNodalCurve (G.gs v) (G.ns v)} {iG : ∀ v, (Ds v).carrier → C.carrier}
    (hx : F.point (fun v => StableNodalCurve.Moduli.mk (Cs v)) = x)
    (hy : G.point (fun v => StableNodalCurve.Moduli.mk (Ds v)) = y)
    (hiF : IsGluingVia C Cs F.joins F.leg iF) (hiG : IsGluingVia C Ds G.joins G.leg iG)
    {σ : Equiv.Perm C.carrier} (hσ : σ ∈ automorphisms C) :
    Sym2.map σ '' gluedPairs Cs F.joins iF ≠ gluedPairs Ds G.joins iG := by
  intro h
  have := F.fintype
  have := G.fintype
  obtain ⟨c, ℓ, hc0, -, -, -, hℓ, -, hnodes, hglue⟩ := exists_nodeChart_gluingLift hg C
  have hiσ := hiF.comp_automorphism hσ
  rw [← IsGluingVia.gluedPairs_comp] at h
  obtain ⟨cF, ℓF, κF, WF, ψF, hcF, -, hκF, hWF, h0F, hWFs, hψF0, hdF, hmF, hlF, -⟩ :=
    hglue Cs _ hiσ
  obtain ⟨cG, ℓG, κG, WG, ψG, hcG, -, hκG, hWG, h0G, -, hψG0, hdG, hmG, hlG, -⟩ := hglue Ds iG hiG
  obtain ⟨cX, lX, -, hX⟩ :=
    F.exists_chart cF fun v => ⟨(hcF v).2.1, (hcF v).2.2.1, (hcF v).2.2.2.1⟩
  obtain ⟨cP, lP, -, hP⟩ :=
    G.exists_chart cG fun v => ⟨(hcG v).2.1, (hcG v).2.2.1, (hcG v).2.2.2.1⟩
  -- the node joined by both and the other one
  obtain ⟨z₀, hz₀⟩ := ncard_eq_one.1 ((IsGluingVia.ncard_gluedPairs hiσ).trans hF)
  obtain ⟨a', rfl⟩ : z₀ ∈ range fun k => s((C.node k).1, (C.node k).2) :=
    hiσ.gluedPairs_subset (hz₀ ▸ mem_singleton z₀)
  obtain ⟨a, ha⟩ : ∃ a : Fin C.nodes, a ≠ a' := by
    have : Nontrivial (Fin C.nodes) := Fin.nontrivial_iff_two_le.2 hN.ge
    exact exists_ne a'
  have hzF := fun k => eq_of_notMem_range hiσ hz₀ hκF (k := k)
  have hzG := fun k => eq_of_notMem_range hiG (h.symm.trans hz₀) hκG (k := k)
  -- the two maps near the centre
  have hcont : Tendsto (fun v => (cX.toFun (lX (ψF v)), cP.toFun (lP (ψG v)))) (𝓝 0)
      (𝓝 (x, y)) := by
    have h1 := ((cX.continuousOn.comp (lX.continuous.comp_continuousOn hdF.continuousOn)
      fun v hv => (hX _ (hmF v hv)).1).continuousAt (hWF.mem_nhds h0F)).tendsto
    have h2 := ((cP.continuousOn.comp (lP.continuous.comp_continuousOn hdG.continuousOn)
      fun v hv => (hP _ (hmG v hv)).1).continuousAt (hWG.mem_nhds h0G)).tendsto
    simp only [comp_apply] at h1 h2
    rw [(hX _ (hmF 0 h0F)).2, hψF0,
      show F.point (fun v => (cF v).toFun
        ((0 : ∀ v, Fin (3 * F.gs v + F.ns v - 3) → ℂ) v)) = x from
        (congrArg F.point (funext fun v => (hcF v).1)).trans hx] at h1
    rw [(hP _ (hmG 0 h0G)).2, hψG0,
      show G.point (fun v => (cG v).toFun
        ((0 : ∀ v, Fin (3 * G.gs v + G.ns v - 3) → ℂ) v)) = y from
        (congrArg G.point (funext fun v => (hcG v).1)).trans hy] at h2
    exact h1.prodMk_nhds h2
  obtain ⟨v, hv⟩ := hℓ fun k => if k = a then 1 else 0
  have hline : Tendsto (fun t : ℂ => t • v) (𝓝[≠] 0) (𝓝 0) :=
    ((continuous_id.smul continuous_const).tendsto' _ _ (zero_smul ℂ v)).mono_left
      nhdsWithin_le_nhds
  obtain ⟨t, ⟨⟨htF, htG⟩, hfibt⟩, ht⟩ := ((hline.eventually (((hWF.eventually_mem h0F).and
    (hWG.eventually_mem h0G)).and (hcont.eventually hfib))).and
      (self_mem_nhdsWithin : ({0}ᶜ : Set ℂ) ∈ 𝓝[≠] (0 : ℂ))).exists
  have hzero : ℓ a' (t • v) = 0 := by simp [congrFun hv a', ha.symm]
  have hfX : f (cX.toFun (lX (ψF (t • v)))) = eY.symm (c.toFun (t • v)) :=
    apply_eq_of_gluingLift hmF hlF (fun w hw => (hX w hw).2)
      (fun C' Cs' h => eY.eq_symm_apply.2 (F.apply_eq C' Cs' h)) htF
      fun k hk => hzF k hk ▸ hzero
  have hfP : p (cP.toFun (lP (ψG (t • v)))) = eY.symm (c.toFun (t • v)) :=
    apply_eq_of_gluingLift hmG hlG (fun w hw => (hP w hw).2)
      (fun C' Cs' h => eY.eq_symm_apply.2 (G.apply_eq C' Cs' h)) htG
      fun k hk => hzG k hk ▸ hzero
  have h2 := hfibt (hfX.trans hfP.symm)
  rw [hfX, Homeomorph.apply_symm_apply] at h2
  obtain ⟨C', hC'⟩ := exists_mk_eq (c.toFun (t • v))
  rw [← hC', moduliNodes_mk, hnodes _ (hWFs htF) C' hC'] at h2
  have hlt := Finite.card_subtype_lt (p := fun k => ℓ k (t • v) = 0) (x := a)
    (by simpa [congrFun hv a] using ht)
  rw [Nat.card_fin] at hlt
  omega

variable {wY : Y → ℕ} {chartY : Y → OrbifoldChart (3 * g + n - 3) Y}
  {F : GluingPresentation eY wX chartX f} {G : GluingPresentation eY wP chartP p}
  {Q : GluingPresentation eY wZ chartZ (f.comp q)}

/-- **The orders agree** at a point over a curve with two nodes where the weights are the orders
of the automorphism groups and the automorphisms move the first node as those fixing the second
do; the condition is asked with both nodes kept. -/
theorem weight_mul_weight_eq_of_agree (hg : 2 < 2 * g + n)
    (hY : ∀ c, IsFamilyChart c → (c.mapHomeomorph eY.symm).IsChartOf wY chartY)
    (hF : F.joins.ncard = 1) (hG : G.joins.ncard = 1) (hQ : Q.joins.ncard = 2)
    (hcomm : ∀ z, p (η z) = f (q z)) {z : Z} (h2 : moduliNodes (eY (f (q z))) = 2)
    (hfib : ∀ᶠ w : X × P in 𝓝 (q z, η z), f w.1 = p w.2 → 2 ≤ moduliNodes (eY (f w.1)))
    (hagree : ∀ (C : StableNodalCurve g n) (Cs : ∀ v, StableNodalCurve (F.gs v) (F.ns v))
      (Ds : ∀ v, StableNodalCurve (G.gs v) (G.ns v))
      (Es : ∀ v, StableNodalCurve (Q.gs v) (Q.ns v)) (iF : ∀ v, (Cs v).carrier → C.carrier)
      (iG : ∀ v, (Ds v).carrier → C.carrier) (iQ : ∀ v, (Es v).carrier → C.carrier),
      F.point (fun v => StableNodalCurve.Moduli.mk (Cs v)) = q z →
      G.point (fun v => StableNodalCurve.Moduli.mk (Ds v)) = η z →
      Q.point (fun v => StableNodalCurve.Moduli.mk (Es v)) = z →
      IsGluingVia C Cs F.joins F.leg iF → IsGluingVia C Ds G.joins G.leg iG →
      IsGluingVia C Es Q.joins Q.leg iQ → C.nodes = 2 →
      eY (f (q z)) = StableNodalCurve.Moduli.mk C →
      gluedPairs Es Q.joins iQ = gluedPairs Cs F.joins iF ∪ gluedPairs Ds G.joins iG →
      Disjoint (gluedPairs Cs F.joins iF) (gluedPairs Ds G.joins iG) →
      (∀ σ ∈ automorphisms C, ∀ w ∈ gluedPairs Cs F.joins iF ∪ gluedPairs Ds G.joins iG,
        Sym2.map σ w = w) →
      ∀ σ ∈ automorphisms C, ∃ τ ∈ automorphisms C,
        (∀ w ∈ gluedPairs Ds G.joins iG, ∀ t ∈ w, τ t = t) ∧
          ∀ w ∈ gluedPairs Cs F.joins iF, ∀ t ∈ w, τ t = σ t) :
    wY (f (q z)) * wZ z = wX (q z) * wP (η z) := by
  let _ := F.fintype
  let _ := G.fintype
  let _ := Q.fintype
  obtain ⟨C, hC⟩ := exists_mk_eq (eY (f (q z)))
  have hN : C.nodes = 2 := by rw [← moduliNodes_mk C, hC, h2]
  obtain ⟨Cs, iF, hCs, hiF⟩ := F.exists_isGluingVia hC.symm
  obtain ⟨Ds, iG, hDs, hiG⟩ := G.exists_isGluingVia (x := η z) (by rw [hcomm, hC])
  obtain ⟨Es, iQ, hEs, hiQ⟩ := Q.exists_isGluingVia (x := z) hC.symm
  obtain ⟨za, hza⟩ := ncard_eq_one.1 (hiF.ncard_gluedPairs.trans hF)
  obtain ⟨zb, hzb⟩ := ncard_eq_one.1 (hiG.ncard_gluedPairs.trans hG)
  have hne : ∀ σ ∈ automorphisms C, Sym2.map σ za ≠ zb := fun σ hσ he =>
    map_gluedPairs_ne hg F G hF hfib hN hCs hDs hiF hiG hσ (by rw [hza, hzb, image_singleton, he])
  have hab : za ≠ zb := fun he => hne 1 (one_mem _) (by simp [he])
  have hnodes : C.nodePairs = {za, zb} := (eq_of_subset_of_ncard_le (insert_subset
    (hiF.gluedPairs_subset (hza ▸ mem_singleton za))
    (singleton_subset_iff.2 (hiG.gluedPairs_subset (hzb ▸ mem_singleton zb))))
    (by rw [ncard_pair hab, ncard_nodePairs, hN]) (finite_range _)).symm
  have hQeq : gluedPairs Es Q.joins iQ = gluedPairs Cs F.joins iF ∪ gluedPairs Ds G.joins iG := by
    rw [hza, hzb, singleton_union, ← hnodes]
    exact eq_of_subset_of_ncard_le hiQ.gluedPairs_subset
      (by rw [hiQ.ncard_gluedPairs, hQ, ncard_nodePairs, hN]) (finite_range _)
  rw [weight_eq_natCard_automorphisms hg eY hY hC.symm, ← hCs, ← hDs, ← hEs, F.weight_point,
    G.weight_point, Q.weight_point]
  have nF := hiF.exists_mem_join (nonempty_of_ncard_ne_zero (hF ▸ one_ne_zero))
  have nG := hiG.exists_mem_join (nonempty_of_ncard_ne_zero (hG ▸ one_ne_zero))
  have nQ := hiQ.exists_mem_join (nonempty_of_ncard_ne_zero (hQ ▸ two_ne_zero))
  refine natCard_automorphisms_mul_eq hiF hiG hiQ hQeq nF nG nQ
    (hagree C Cs Ds Es iF iG iQ hCs hDs hEs hiF hiG hiQ hN hC.symm hQeq ?_ fun σ hσ w hw => ?_)
  · rw [hza, hzb, disjoint_singleton]
    exact hab
  · have := map_eq_self_of_ne hσ hnodes (hne σ hσ)
    rw [hza, hzb] at hw
    rcases hw with rfl | rfl
    exacts [this.1, this.2]

/-- **A separating node is met once by the automorphisms**: they fix its branches. -/
theorem weight_mul_weight_eq_of_separating (hg : 2 < 2 * g + n)
    (hY : ∀ c, IsFamilyChart c → (c.mapHomeomorph eY.symm).IsChartOf wY chartY)
    (hF : F.joins.ncard = 1) (hG : G.joins.ncard = 1) (hQ : Q.joins.ncard = 2)
    (hcomm : ∀ z, p (η z) = f (q z)) {z : Z} (h2 : moduliNodes (eY (f (q z))) = 2)
    (hfib : ∀ᶠ w : X × P in 𝓝 (q z, η z), f w.1 = p w.2 → 2 ≤ moduliNodes (eY (f w.1)))
    (h : Nontrivial F.ι ∨ Nontrivial G.ι) :
    wY (f (q z)) * wZ z = wX (q z) * wP (η z) := by
  refine weight_mul_weight_eq_of_agree hg hY hF hG hQ hcomm h2 hfib ?_
  intro C Cs Ds Es iF iG iQ _ _ _ hiF hiG _ _ _ _ hd hkeep σ hσ
  obtain ⟨za, hza⟩ := ncard_eq_one.1 (hiF.ncard_gluedPairs.trans hF)
  obtain ⟨zb, hzb⟩ := ncard_eq_one.1 (hiG.ncard_gluedPairs.trans hG)
  have hab : za ≠ zb := by rwa [hza, hzb, disjoint_singleton] at hd
  have hσa := hkeep σ hσ za (Or.inl (hza ▸ mem_singleton za))
  have hσb := hkeep σ hσ zb (Or.inr (hzb ▸ mem_singleton zb))
  have key : ∀ {ι : Type} {gs ns : ι → ℕ} {Cs : ∀ v, StableNodalCurve (gs v) (ns v)}
      {joins : Set (Sym2 (Σ v, Fin (ns v)))} {leg : Fin n → Σ v, Fin (ns v)}
      {i : ∀ v, (Cs v).carrier → C.carrier}, Nontrivial ι → IsGluingVia C Cs joins leg i →
      joins.ncard = 1 → ∀ {w w' : Sym2 C.carrier}, gluedPairs Cs joins i = {w} →
      w' ∈ C.nodePairs → w' ≠ w → Sym2.map σ w = w → Sym2.map σ w' = w' →
      ∀ t ∈ w, σ t = t := by
    intro ι gs ns Cs joins leg i hι hI hj w w' hw hw' hne h₁ h₂
    obtain ⟨z₀, rfl⟩ := ncard_eq_one.1 hj
    induction z₀ using Sym2.ind with
    | h a b =>
      have hcover : ∀ v, v = a.1 ∨ v = b.1 := fun v => by
        obtain ⟨_, rfl, r, hr, rfl⟩ := hI.exists_mem_join (singleton_nonempty _) v
        rcases Sym2.mem_iff.1 hr with rfl | rfl
        exacts [Or.inl rfl, Or.inr rfl]
      refine hI.apply_eq_self_of_separating rfl (fun he => ?_) hcover hσ hw hw' hne h₁ h₂
      obtain ⟨u, v, huv⟩ := exists_pair_ne ι
      exact huv (((hcover u).elim id fun h => h.trans he.symm).trans
        ((hcover v).elim id fun h => h.trans he.symm).symm)
  rcases h with h | h
  · refine ⟨1, one_mem _, fun _ _ _ _ => rfl, fun w hw t ht => ?_⟩
    rw [hza, mem_singleton_iff] at hw
    subst hw
    exact (key h hiF hF hza (hiG.gluedPairs_subset (hzb ▸ mem_singleton zb)) hab.symm hσa hσb t
      ht).symm
  · refine ⟨σ, hσ, fun w hw => ?_, fun _ _ _ _ => rfl⟩
    rw [hzb, mem_singleton_iff] at hw
    subst hw
    exact key h hiG hG hzb (hiF.gluedPairs_subset (hza ▸ mem_singleton za)) hab hσb hσa

/-- **Two nodes between two pieces, one of which has a mark**: the automorphisms fix their
branches. -/
theorem weight_mul_weight_eq_of_cross (hg : 2 < 2 * g + n)
    (hY : ∀ c, IsFamilyChart c → (c.mapHomeomorph eY.symm).IsChartOf wY chartY)
    (hF : F.joins.ncard = 1) (hG : G.joins.ncard = 1) (hQ : Q.joins.ncard = 2)
    (hcomm : ∀ z, p (η z) = f (q z)) {z : Z} (h2 : moduliNodes (eY (f (q z))) = 2)
    (hfib : ∀ᶠ w : X × P in 𝓝 (q z, η z), f w.1 = p w.2 → 2 ≤ moduliNodes (eY (f w.1)))
    (hcross : ∀ a b, s(a, b) ∈ Q.joins → a.1 ≠ b.1) (htwo : Nat.card Q.ι = 2) (hn : 1 ≤ n) :
    wY (f (q z)) * wZ z = wX (q z) * wP (η z) := by
  refine weight_mul_weight_eq_of_agree hg hY hF hG hQ hcomm h2 hfib ?_
  intro C Cs Ds Es iF iG iQ _ _ _ _ _ hiQ _ _ hQeq _ hkeep σ hσ
  refine ⟨σ, hσ, fun w hw t ht => ?_, fun _ _ _ _ => rfl⟩
  have hwQ : w ∈ gluedPairs Es Q.joins iQ := hQeq ▸ Or.inr hw
  have hinv : gluedPairs Es Q.joins iQ ⊆ Sym2.map σ '' gluedPairs Es Q.joins iQ := fun y hy =>
    ⟨y, hy, hkeep σ hσ y (hQeq ▸ hy)⟩
  have hfixw := hkeep σ hσ w (Or.inr hw)
  obtain ⟨z₀, hz₀, rfl⟩ := hwQ
  induction z₀ using Sym2.ind with
  | h a b =>
    let k : Fin n := ⟨0, hn⟩
    have := Q.fintype
    have hmem : (Q.leg k).1 = a.1 ∨ (Q.leg k).1 = b.1 := by
      classical
      by_contra! hk
      have hle := Finset.card_le_univ ({(Q.leg k).1, a.1, b.1} : Finset Q.ι)
      rw [Finset.card_insert_of_notMem (by simp [hk.1, hk.2]),
        Finset.card_pair (hcross a b hz₀), ← Nat.card_eq_fintype_card, htwo] at hle
      omega
    rw [Sym2.map_mk] at hfixw ht
    rcases hmem with hk | hk
    · obtain ⟨h₁, h₂⟩ := hiQ.apply_eq_self_of_leg hσ hinv (hcross a b hz₀) hk hfixw
      rcases Sym2.mem_iff.1 ht with rfl | rfl <;> assumption
    · obtain ⟨h₁, h₂⟩ := hiQ.apply_eq_self_of_leg hσ hinv (hcross a b hz₀).symm hk
        (by rw [Sym2.eq_swap]; exact hfixw)
      rcases Sym2.mem_iff.1 ht with rfl | rfl <;> assumption

/-- **Two loops of an irreducible piece.** -/
theorem weight_mul_weight_eq_of_loop {M : ModuliIntersectionData.{1}}
    {e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n} (he : IsGluingHomeomorph M e)
    {G g g' n : ℕ} (hs : 2 < 2 * G + n) (h : g + 1 = G) (h' : g' + 1 = g) {dX m : ℕ}
    {wY : M.space G n → ℕ} {chartY : M.space G n → OrbifoldChart (3 * G + n - 3) (M.space G n)}
    (hY : ∀ c, IsFamilyChart c → (c.mapHomeomorph (e G n).symm).IsChartOf wY chartY)
    {wX : M.space g (n + 2) → ℕ} {chartX : M.space g (n + 2) → OrbifoldChart dX (M.space g (n + 2))}
    {wZ : M.space g' (n + 2 + 2) → ℕ}
    {chartZ : M.space g' (n + 2 + 2) → OrbifoldChart m (M.space g' (n + 2 + 2))}
    (F : GluingPresentation (e G n) wX chartX (M.glueNonsep (n := n) h).hom)
    (Q : GluingPresentation (e G n) wZ chartZ
      ((M.glueNonsep (n := n) h).hom.comp (M.glueNonsep (n := n + 2) h').hom))
    (hF : F.joins.ncard = 1) (hQ : Q.joins.ncard = 2)
    {η : C(M.space g' (n + 2 + 2), M.space g (n + 2))}
    (hη : ∀ z, η z = M.glueNonsep (n := n + 2) h' (M.relabel (g := g') (pairExchange n) z))
    (hcomm : ∀ z, M.glueNonsep (n := n) h (η z) =
      M.glueNonsep (n := n) h (M.glueNonsep (n := n + 2) h' z))
    {z : M.space g' (n + 2 + 2)}
    (h2 : moduliNodes (e G n (M.glueNonsep (n := n) h (M.glueNonsep (n := n + 2) h' z))) = 2)
    (hfib : ∀ᶠ w : M.space g (n + 2) × M.space g (n + 2) in
      𝓝 (M.glueNonsep (n := n + 2) h' z, η z),
      M.glueNonsep (n := n) h w.1 = M.glueNonsep (n := n) h w.2 →
        2 ≤ moduliNodes (e G n (M.glueNonsep (n := n) h w.1)))
    (heq : ∀ z', M.glueNonsep (n := n + 2) h' z' = M.glueNonsep (n := n + 2) h' z →
      η z' = η z → z' = z) :
    wY (M.glueNonsep (n := n) h (M.glueNonsep (n := n + 2) h' z)) * wZ z =
      wX (M.glueNonsep (n := n + 2) h' z) * wX (η z) := by
  refine weight_mul_weight_eq_of_agree (F := F) (G := F) (Q := Q) hs hY hF hF hQ hcomm h2 hfib ?_
  intro C Cs Ds Es iF iG iQ _ _ _ hiF hiG hiQ hN hC hQeq hd hkeep σ hσ
  obtain ⟨za, hza⟩ := ncard_eq_one.1 (hiF.ncard_gluedPairs.trans hF)
  obtain ⟨zb, hzb⟩ := ncard_eq_one.1 (hiG.ncard_gluedPairs.trans hF)
  have hab : za ≠ zb := by rwa [hza, hzb, disjoint_singleton] at hd
  have hnodes : C.nodePairs = {za, zb} := by
    have := eq_of_subset_of_ncard_le hiQ.gluedPairs_subset
      (by rw [hiQ.ncard_gluedPairs, hQ, ncard_nodePairs, hN]) (finite_range _)
    rw [← this, hQeq, hza, hzb, singleton_union]
  obtain ⟨τ, hτ, hτb, hτa⟩ := he.exists_agree_of_loop h h'
    (fun z' h₁ h₂ => heq z' h₁ (by rw [hη, hη]; exact h₂)) hC hab hnodes hσ
    (hkeep σ hσ za (Or.inl (hza ▸ mem_singleton za)))
    (hkeep σ hσ zb (Or.inr (hzb ▸ mem_singleton zb)))
  refine ⟨τ, hτ, fun w hw t ht => ?_, fun w hw t ht => ?_⟩
  · rw [hzb, mem_singleton_iff] at hw
    exact hτb t (hw ▸ ht)
  · rw [hza, mem_singleton_iff] at hw
    exact hτa t (hw ▸ ht)

end StableMappingClass.Recon
