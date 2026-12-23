/-
Generic models for all pairs of crossings of opposite signs.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.Model
import Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.Arcs
import Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.GoodMeridians
import Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.Pairing
import Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.Wedge

/-!
# Models for all pairs of crossings

Let two families of spheres cross along fibres with signed counts plus or minus the identity
matrix and let what is left of an open set be simply connected.  The crossings other than one for
each index fall into pairs of opposite signs, disjoint arcs join the pairs, and each pair has a
generic model of an immersed Whitney disc; the models are disjoint near their frontiers.

## Main results

* `SimplyConnectedFour.exists_genericModels`: the models and the crossings which survive.
-/

open Set Function Filter Topology Metric Module Canon HandleCalculus.Wall
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- A finite set of the sphere misses some point. -/
private theorem exists_notMem_of_finite {C : Set S2} (hC : C.Finite) : ∃ x, x ∉ C := by
  let p : S2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  by_contra! h
  exact Set.infinite_range_of_injective (injective_planeChart p) (hC.subset fun x _ => h x)

/-- Disjoint compact sets, finitely many, have disjoint open neighbourhoods. -/
private theorem exists_disjoint_nhds {Y κ : Type*} [TopologicalSpace Y] [T2Space Y] [Finite κ]
    {E : κ → Set Y} (hE : ∀ k, IsCompact (E k)) (hd : Pairwise (Disjoint on E)) :
    ∃ V : κ → Set Y, (∀ k, IsOpen (V k)) ∧ (∀ k, E k ⊆ V k) ∧ Pairwise (Disjoint on V) := by
  classical
  have h : ∀ k l : κ, ∃ A B : Set Y, IsOpen A ∧ IsOpen B ∧ E k ⊆ A ∧
      (k ≠ l → E l ⊆ B ∧ Disjoint A B) := fun k l => by
    by_cases hkl : k = l
    · exact ⟨univ, ∅, isOpen_univ, isOpen_empty, subset_univ _, fun h => absurd hkl h⟩
    · obtain ⟨A, B, hA, hB, h1, h2, h3⟩ :=
        SeparatedNhds.of_isCompact_isCompact (hE k) (hE l) (hd hkl)
      exact ⟨A, B, hA, hB, h1, fun _ => ⟨h2, h3⟩⟩
  choose A B hA hB hEA hEB using h
  refine ⟨fun k => (⋂ l, A k l) ∩ ⋂ l, if l = k then univ else B l k, fun k => ?_, fun k => ?_,
    fun k l hkl => ?_⟩
  · refine (isOpen_iInter_of_finite fun l => hA k l).inter (isOpen_iInter_of_finite fun l => ?_)
    split_ifs
    exacts [isOpen_univ, hB l k]
  · refine subset_inter (subset_iInter fun l => hEA k l) (subset_iInter fun l => ?_)
    split_ifs with h
    exacts [subset_univ _, (hEB l k h).1]
  · refine (hEB k l hkl).2.mono (inter_subset_left.trans (iInter_subset _ l))
      (inter_subset_right.trans ((iInter_subset _ k).trans ?_))
    rw [if_neg hkl]

/-- Signs which cancel have determinants of product less than zero. -/
private theorem det_mul_neg_of_planeSign {A B : ℂ →L[ℝ] ℂ} (hA : A.det ≠ 0) (hB : B.det ≠ 0)
    (h : planeSign A + planeSign B = 0) : A.det * B.det < 0 := by
  unfold planeSign at h
  rcases lt_or_gt_of_ne hA with ha | ha <;> rcases lt_or_gt_of_ne hB with hb | hb
  · simp [ha.not_gt, hb.not_gt] at h
  · exact mul_neg_of_neg_of_pos ha hb
  · exact mul_neg_of_pos_of_neg ha hb
  · simp [ha, hb] at h

variable {X : ClosedFour} {ι : Type} [Fintype ι] {F G : ι → SphereModel → X.carrier}
  {O S : Set X.carrier}

/-- **Models for all pairs.** -/
theorem exists_genericModels (hF : ∀ i, IsSphereTube X (F i))
    (hFd : Pairwise fun i j => Disjoint (sphereCore (F i)) (sphereCore (F j)))
    (hG : ∀ j, IsSphereTube X (G j))
    (hGd : Pairwise fun i j => Disjoint (sphereCore (G i)) (sphereCore (G j)))
    (hO : IsOpen O) (hFO : ∀ i, sphereCore (F i) ⊆ O) (hGO : ∀ j, sphereCore (G j) ⊆ O)
    (hS : S = O \ ((⋃ i, sphereCore (F i)) ∪ ⋃ j, sphereCore (G j))) [SimplyConnectedSpace ↥S]
    (hcr : ∀ i j, ∃ s, IsCrossed (F i) (G j) s)
    (hsum : ∀ i j (o o' : S2), F i (-o, 0) ∉ sphereCore (G j) → ∀ P : Finset ℂ,
      (∀ z, chartTube (F i) o (z, 0) ∈ sphereCore (G j) ↔ z ∈ P) →
      (∀ z ∈ P, chartTube (F i) o (z, 0) ∈ range (chartTube (G j) o')) →
      ∀ D : ℂ → ℂ →L[ℝ] ℂ,
        (∀ z ∈ P, HasFDerivAt (fun w => crossingNormal (F i) (G j) o o' (w, 0)) (D z) z) →
        (∀ z ∈ P, (D z).det ≠ 0) →
        (i = j → (∑ z ∈ P, planeSign (D z)).natAbs = 1) ∧
          (i ≠ j → ∑ z ∈ P, planeSign (D z) = 0)) :
    ∃ (κ : Type) (_ : Fintype κ) (a b : κ → ι) (Φ : κ → ℂ × ℂ → X.carrier)
      (U N : κ → Set (ℂ × ℂ)) (p : ι → S2),
      (∀ k, IsGenericModel S (F (a k)) (G (b k)) (Φ k) (U k) (N k)) ∧
      Pairwise (Disjoint on fun k => Φ k '' U k) ∧
      (∀ k, ∀ z ∈ U k, (Φ k z ∈ ⋃ i, sphereCore (F i) ↔ z ∈ sheet) ∧
        (Φ k z ∈ ⋃ j, sphereCore (G j) ↔ z ∈ sheet') ∧ Φ k z ∈ O) ∧
      (∀ k, ∀ z ∈ U k, z ∈ sheet' → z ∉ sheet →
        IsSpinOn X.orientation S → IsSpinNear X S (Φ k z)) ∧
      (∀ i, F i (p i, 0) ∈ sphereCore (G i)) ∧
      ((⋃ i, sphereCore (F i)) ∩ ⋃ j, sphereCore (G j)) \
        ⋃ k, Φ k '' {((-1 : ℂ), (0 : ℂ)), ((1 : ℂ), (0 : ℂ))} = range fun i => F i (p i, 0) := by
  classical
  set A := ⋃ i, sphereCore (F i)
  set B := ⋃ j, sphereCore (G j)
  choose s hs hfib₀ using hcr
  -- finitely many crossings
  have hfinij : ∀ i j, (sphereCore (F i) ∩ sphereCore (G j)).Finite := fun i j => by
    rw [hs i j]
    exact (s i j).finite_toSet.image _
  have hfin : (A ∩ B).Finite := by
    refine (finite_iUnion fun i => finite_iUnion fun j => hfinij i j).subset ?_
    rintro y ⟨hyA, hyB⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hyA
    obtain ⟨j, hj⟩ := mem_iUnion.1 hyB
    exact mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, hi, hj⟩⟩
  have hFfin : ∀ i, {x : S2 | F i (x, 0) ∈ B}.Finite := fun i =>
    (hfin.preimage (hF i).injective_core.injOn).subset fun x hx =>
      ⟨mem_iUnion.2 ⟨i, (x, 0), rfl, rfl⟩, hx⟩
  have hGfin : ∀ j, {x : S2 | G j (x, 0) ∈ A}.Finite := fun j =>
    (hfin.preimage (hG j).injective_core.injOn).subset fun x hx =>
      ⟨hx, mem_iUnion.2 ⟨j, (x, 0), rfl, rfl⟩⟩
  -- the charts
  choose n hn using fun i => exists_notMem_of_finite (hFfin i)
  choose n' hn' using fun j => exists_notMem_of_finite (hGfin j)
  let o : ι → S2 := fun i => -n i
  let o' : ι → S2 := fun j => -n' j
  have ho : ∀ i, F i (-o i, 0) ∉ B := fun i => by simpa [o] using hn i
  have ho' : ∀ j, G j (-o' j, 0) ∉ A := fun j => by simpa [o'] using hn' j
  have hPfin : ∀ i, {z : ℂ | chartTube (F i) (o i) (z, 0) ∈ B}.Finite := fun i =>
    ((hFfin i).preimage (injective_planeChart (o i)).injOn).subset fun z hz => by
      rwa [mem_ofPred_eq, chartTube_zero] at hz
  have hPfin' : ∀ j, {z : ℂ | chartTube (G j) (o' j) (z, 0) ∈ A}.Finite := fun j =>
    ((hGfin j).preimage (injective_planeChart (o' j)).injOn).subset fun z hz => by
      rwa [mem_ofPred_eq, chartTube_zero] at hz
  let P : ι → ι → Finset ℂ := fun i j =>
    (hPfin i).toFinset.filter fun z => chartTube (F i) (o i) (z, 0) ∈ sphereCore (G j)
  have hP : ∀ i j z, chartTube (F i) (o i) (z, 0) ∈ sphereCore (G j) ↔ z ∈ P i j := fun i j z => by
    simp only [P, Finset.mem_filter, Finite.mem_toFinset, mem_ofPred_eq]
    exact ⟨fun h => ⟨mem_iUnion.2 ⟨j, h⟩, h⟩, And.right⟩
  have hr : ∀ i j, ∀ z ∈ P i j,
      chartTube (F i) (o i) (z, 0) ∈ range (chartTube (G j) (o' j)) := fun i j z hz => by
    obtain ⟨⟨x, w⟩, hw, hx⟩ := (hP i j z).2 hz
    obtain rfl : w = 0 := hw
    rw [range_chartTube]
    refine ⟨(x, 0), ⟨fun he : x = -o' j => ho' j ?_, trivial⟩, hx⟩
    rw [← he, hx, chartTube_zero]
    exact mem_iUnion.2 ⟨i, _, rfl, rfl⟩
  let g : ι → ι → ℂ → ℂ := fun i j z =>
    (tubeCoords (G j) (o' j) (chartTube (F i) (o i) (z, 0))).1
  have hgz : ∀ i j, ∀ z ∈ P i j,
      chartTube (F i) (o i) (z, 0) = chartTube (G j) (o' j) (g i j z, 0) := fun i j z hz => by
    conv_lhs => rw [← (hG j).chartTube_tubeCoords (hr i j z hz)]
    refine congrArg _ (Prod.ext rfl ?_)
    exact ((hG j).chartTube_mem_core_iff (o' j)).1
      (((hG j).chartTube_tubeCoords (hr i j z hz)).symm ▸ (hP i j z).2 hz)
  have hcrs : ∀ i j x, F i (x, 0) ∈ sphereCore (G j) → ∃ V, IsOpen V ∧ F i (x, 0) ∈ V ∧
      sphereCore (G j) ∩ V = F i '' ({x} ×ˢ univ) ∩ V := fun i j x hx => by
    obtain ⟨x', hx', he⟩ := (hs i j).subset ⟨⟨(x, 0), rfl, rfl⟩, hx⟩
    exact (hF i).injective_core he ▸ hfib₀ i j x' hx'
  have hfib : ∀ i j, ∀ z ∈ P i j, ∀ᶠ x in 𝓝 ((z, 0) : ℂ × ℂ),
      (chartTube (F i) (o i) x ∈ sphereCore (G j) ↔ x.1 = z) := fun i j z hz => by
    have hz' := (hP i j z).2 hz
    rw [chartTube_zero] at hz'
    obtain ⟨V, hV, hpV, hVe⟩ := hcrs i j _ hz'
    have hc := ((hF i).isLocalDiffeomorph_chartTube (o i)).contMDiff.continuous
    filter_upwards [(hV.preimage hc).mem_nhds (show chartTube (F i) (o i) (z, 0) ∈ V by
      rwa [chartTube_zero])] with x hx
    constructor
    · intro hxG
      obtain ⟨q, hq, hqe⟩ := (hVe.subset ⟨hxG, hx⟩).1
      have hq1 : q.1 = planeChart (o i) x.1 := congrArg Prod.fst ((hF i).injective hqe)
      exact injective_planeChart (o i) (hq1.symm.trans hq.1)
    · intro h1
      exact (hVe.symm.subset ⟨⟨(planeChart (o i) x.1, _), ⟨show planeChart (o i) x.1 = planeChart (o i) z by rw [h1],
        trivial⟩, rfl⟩, hx⟩).1
  choose! C D E hcra hE hEC using fun i j z hz =>
    exists_isCrossingAt (hF i) (hG j) (hgz i j z hz) (hfib i j z hz)
  have hsum' : ∀ i j, (i = j → (∑ z ∈ P i j, planeSign (D i j z)).natAbs = 1) ∧
      (i ≠ j → ∑ z ∈ P i j, planeSign (D i j z) = 0) := fun i j =>
    hsum i j (o i) (o' j) (fun h => ho i (mem_iUnion.2 ⟨j, h⟩)) (P i j) (hP i j) (hr i j) _
      (fun z hz => (hcra i j z hz).hasFDerivAt_normal) fun z hz => (hcra i j z hz).det_ne
  -- the pairs
  choose κ₀ hκ₀ a₀ b₀ hinj₀ hmem₀ hcard₀ using fun i j =>
    exists_sign_pairing (P i j) (fun z => planeSign (D i j z)) fun z _ => by
      unfold planeSign
      split_ifs <;> simp
  let κ : Type := Σ ij : ι × ι, κ₀ ij.1 ij.2
  let ia : κ → ι := fun k => k.1.1
  let jb : κ → ι := fun k => k.1.2
  let za : κ → ℂ := fun k => a₀ _ _ k.2
  let zb : κ → ℂ := fun k => b₀ _ _ k.2
  let ends : κ ⊕ κ → ℂ := Sum.elim za zb
  let idx : κ ⊕ κ → κ := Sum.elim id id
  let pt : κ ⊕ κ → X.carrier := fun e =>
    chartTube (F (ia (idx e))) (o (ia (idx e))) (ends e, 0)
  have hmemP : ∀ e, ends e ∈ P (ia (idx e)) (jb (idx e)) := fun e => by
    rcases e with k | k
    exacts [(hmem₀ _ _ k.2).1, (hmem₀ _ _ k.2).2.1]
  have hptF : ∀ e, pt e ∈ sphereCore (F (ia (idx e))) := fun e =>
    ((hF _).chartTube_mem_core_iff _).2 rfl
  have hptG : ∀ e, pt e ∈ sphereCore (G (jb (idx e))) := fun e => (hP _ _ _).2 (hmemP e)
  have hptu : ∀ e, pt e = chartTube (G (jb (idx e))) (o' (jb (idx e)))
      (g (ia (idx e)) (jb (idx e)) (ends e), 0) := fun e => hgz _ _ _ (hmemP e)
  have hpt : Injective pt := by
    intro e e' h
    have hi : ia (idx e) = ia (idx e') := by_contra fun hne =>
      disjoint_left.1 (hFd hne) (hptF e) (h ▸ hptF e')
    have hj : jb (idx e) = jb (idx e') := by_contra fun hne =>
      disjoint_left.1 (hGd hne) (hptG e) (h ▸ hptG e')
    have key : ∀ k k' : κ, k.1 = k'.1 → ∀ e e' : κ ⊕ κ, idx e = k → idx e' = k' →
        pt e = pt e' → e = e' := by
      rintro ⟨⟨i, j⟩, x⟩ ⟨⟨i', j'⟩, x'⟩ hij e e' he he' h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (i, j) = (i', j') from hij)
      rcases e with k | k <;> rcases e' with k' | k' <;>
        (simp only [idx, Sum.elim_inl, Sum.elim_inr, id_eq] at he he'; subst he; subst he') <;>
        have hz := congrArg Prod.fst ((hF i).injective_chartTube (o i) h)
      · rw [Sum.inl_injective (hinj₀ i j (a₁ := Sum.inl x) (a₂ := Sum.inl x') hz)]
      · exact (Sum.inl_ne_inr (hinj₀ i j (a₁ := Sum.inl x) (a₂ := Sum.inr x') hz)).elim
      · exact (Sum.inr_ne_inl (hinj₀ i j (a₁ := Sum.inr x) (a₂ := Sum.inl x') hz)).elim
      · rw [Sum.inr_injective (hinj₀ i j (a₁ := Sum.inr x) (a₂ := Sum.inr x') hz)]
    exact key _ _ (Prod.ext hi hj) e e' rfl rfl h
  -- the arcs
  have harcF : ∀ i, ∃ ψ : {k : κ // ia k = i} → ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ,
      (∀ k, ψ k (-1) = za k.1) ∧ (∀ k, ψ k 1 = zb k.1) ∧
      (∀ k w, 0 < (fderiv ℝ (ψ k) w).det) ∧
      (∀ k (t : ℝ), t ∈ Icc (-1) 1 → ψ k t ∈ {z : ℂ | chartTube (F i) (o i) (z, 0) ∈ B} →
        t = -1 ∨ t = 1) ∧
      ∀ k l (u v : ℝ), u ∈ Icc (-1) 1 → v ∈ Icc (-1) 1 → ψ k u = ψ l v → k = l := fun i => by
    refine exists_disjoint_arcs (hPfin i) fun e e' h => ?_
    have h' : pt (Sum.map Subtype.val Subtype.val e) = pt (Sum.map Subtype.val Subtype.val e') := by
      rcases e with ⟨k, hk⟩ | ⟨k, hk⟩ <;> rcases e' with ⟨k', hk'⟩ | ⟨k', hk'⟩ <;>
        simp only [pt, idx, ends, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, id_eq,
          hk, hk'] at h ⊢ <;> rw [h]
    exact (Subtype.val_injective.sumMap Subtype.val_injective) (hpt h')
  have harcG : ∀ j, ∃ ψ : {k : κ // jb k = j} → ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ,
      (∀ k, ψ k (-1) = g (ia k.1) (jb k.1) (za k.1)) ∧
      (∀ k, ψ k 1 = g (ia k.1) (jb k.1) (zb k.1)) ∧
      (∀ k w, 0 < (fderiv ℝ (ψ k) w).det) ∧
      (∀ k (t : ℝ), t ∈ Icc (-1) 1 → ψ k t ∈ {z : ℂ | chartTube (G j) (o' j) (z, 0) ∈ A} →
        t = -1 ∨ t = 1) ∧
      ∀ k l (u v : ℝ), u ∈ Icc (-1) 1 → v ∈ Icc (-1) 1 → ψ k u = ψ l v → k = l := fun j => by
    refine exists_disjoint_arcs (hPfin' j) fun e e' h => ?_
    have h' : pt (Sum.map Subtype.val Subtype.val e) = pt (Sum.map Subtype.val Subtype.val e') := by
      rw [hptu, hptu]
      rcases e with ⟨k, hk⟩ | ⟨k, hk⟩ <;> rcases e' with ⟨k', hk'⟩ | ⟨k', hk'⟩ <;>
        simp only [idx, ends, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, id_eq,
          hk, hk'] at h ⊢ <;> rw [h]
    exact (Subtype.val_injective.sumMap Subtype.val_injective) (hpt h')
  choose ψF hψFa hψFb hψFd hψFP hψFinj using harcF
  choose ψG hψGa hψGb hψGd hψGP hψGinj using harcG
  let ψ : κ → ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ := fun k => ψF (ia k) ⟨k, rfl⟩
  let ψ' : κ → ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ := fun k => ψG (jb k) ⟨k, rfl⟩
  have hψk : ∀ i k (e : ia k = i), ψF i ⟨k, e⟩ = ψ k := by
    intro i k e
    subst e
    rfl
  have hψk' : ∀ j k (e : jb k = j), ψG j ⟨k, e⟩ = ψ' k := by
    intro j k e
    subst e
    rfl
  -- the models
  have hmodel : ∀ k, ∃ Θ N, IsWhitneyModel (F (ia k)) (G (jb k)) (planeChart (o (ia k)) (za k))
      (planeChart (o (ia k)) (zb k)) Θ N ∧
      (∀ x ∈ whitneyEdge, x.im = 0 →
        Θ (x, 0) = chartTube (F (ia k)) (o (ia k)) (ψ k x.re, 0)) ∧
      ∀ x ∈ whitneyEdge, x.im = 1 - x.re ^ 2 →
        Θ (x, 0) = chartTube (G (jb k)) (o' (jb k)) (ψ' k x.re, 0) := fun k => by
    obtain ⟨ha, hb, hab⟩ := hmem₀ _ _ k.2
    have h₁ := hcra (ia k) (jb k) (za k) ha
    have h₂ := hcra (ia k) (jb k) (zb k) hb
    have hD := det_mul_neg_of_planeSign h₁.det_ne h₂.det_ne hab
    exact exists_model_of_arcs (hF _) (hG _) h₁ h₂
      (det_fibre_mul_neg (hF _) (hG _) h₁ h₂ hD) hD (ψ k) (ψ' k) (hψFa _ _) (hψFb _ _)
      (hψFd _ _) (fun t ht h => hψFP _ _ t ht (mem_iUnion.2 ⟨_, h⟩)) (hψGa _ _) (hψGb _ _)
      (hψGd _ _) fun t ht h => hψGP _ _ t ht (mem_iUnion.2 ⟨_, h⟩)
  choose Θ N₀ hm hax hpar using hmodel
  have hends : ∀ (x : ℂ), x ∈ whitneyEdge → x.re = -1 ∨ x.re = 1 →
      x.im = 0 ∧ x.im = 1 - x.re ^ 2  := fun x hx h => by
    have h2 : x.re ^ 2 = 1 := by rcases h with h | h <;> simp [h]
    constructor <;> linarith [hx.1.1, hx.1.2]
  have hre : ∀ x ∈ whitneyEdge, x.re ∈ Icc (-1 : ℝ) 1 := fun x hx =>
    abs_le.1 ((sq_le_one_iff_abs_le_one _).1 (by linarith [hx.1.1, hx.1.2]))
  -- a point of both families on an edge is a corner
  have hboth : ∀ k, ∀ x ∈ whitneyEdge, Θ k (x, 0) ∈ A ∩ B → ∃ e, idx e = k ∧ pt e = Θ k (x, 0) := by
    intro k x hx hAB
    have ht : x.re = -1 ∨ x.re = 1 := by
      rcases hx.2 with h | h
      · exact hψFP _ ⟨k, rfl⟩ x.re (hre x hx) (show chartTube _ _ (ψ k x.re, 0) ∈ B from
          hax k x hx h ▸ hAB.2)
      · exact hψGP _ ⟨k, rfl⟩ x.re (hre x hx) (show chartTube _ _ (ψ' k x.re, 0) ∈ A from
          hpar k x hx h ▸ hAB.1)
    rw [hax k x hx (hends x hx ht).1]
    rcases ht with ht | ht
    · exact ⟨Sum.inl k, rfl, by
        rw [show ((x.re : ℂ)) = -1 by simp [ht], hψFa]
        rfl⟩
    · exact ⟨Sum.inr k, rfl, by
        rw [show ((x.re : ℂ)) = 1 by simp [ht], hψFb]
        rfl⟩
  -- away from the other cores
  let others : κ → Set X.carrier := fun k =>
    (⋃ i : {i // i ≠ ia k}, sphereCore (F i.1)) ∪ ⋃ j : {j // j ≠ jb k}, sphereCore (G j.1)
  have hothers : ∀ k, IsClosed (others k) := fun k =>
    (isClosed_iUnion_of_finite fun i : {i // i ≠ ia k} => (hF i.1).isClosed_core).union
      (isClosed_iUnion_of_finite fun j : {j // j ≠ jb k} => (hG j.1).isClosed_core)
  let N₁ : κ → Set (ℂ × ℂ) := fun k => N₀ k ∩ Θ k ⁻¹' (O \ others k)
  have hN₁ : ∀ k, IsOpen (N₁ k) := fun k => ContinuousOn.isOpen_inter_preimage
    (fun z hz => ((hm k).isLocalDiffeomorphAt z hz).contMDiffAt.continuousAt.continuousWithinAt)
    (hm k).isOpen (hO.sdiff (hothers k))
  have hcoreEdge : ∀ k, ∀ x ∈ whitneyEdge, (Θ k (x, 0) ∈ sphereCore (F (ia k)) ∧ x.im = 0) ∨
      (Θ k (x, 0) ∈ sphereCore (G (jb k)) ∧ x.im = 1 - x.re ^ 2) := fun k x hx =>
    hx.2.imp (fun h => ⟨hax k x hx h ▸ ((hF _).chartTube_mem_core_iff _).2 rfl, h⟩)
      fun h => ⟨hpar k x hx h ▸ ((hG _).chartTube_mem_core_iff _).2 rfl, h⟩
  have hedge₁ : ∀ k, whitneyEdge ×ˢ {0} ⊆ N₁ k := fun k => by
    rintro ⟨x, y⟩ ⟨hx, rfl : y = 0⟩
    refine ⟨(hm k).edge_subset ⟨hx, rfl⟩, ?_, ?_⟩
    · exact (hcoreEdge k x hx).elim (fun h => hFO _ h.1) fun h => hGO _ h.1
    · rintro (h | h) <;> obtain ⟨⟨i, hi⟩, hy⟩ := mem_iUnion.1 h
      · rcases hcoreEdge k x hx with h' | h'
        · exact disjoint_left.1 (hFd hi) hy h'.1
        · obtain ⟨e, he, hpe⟩ := hboth k x hx ⟨mem_iUnion.2 ⟨i, hy⟩, mem_iUnion.2 ⟨_, h'.1⟩⟩
          have hq := hptF e
          rw [hpe, he] at hq
          exact disjoint_left.1 (hFd hi) hy hq
      · rcases hcoreEdge k x hx with h' | h'
        · obtain ⟨e, he, hpe⟩ := hboth k x hx ⟨mem_iUnion.2 ⟨_, h'.1⟩, mem_iUnion.2 ⟨i, hy⟩⟩
          have hq := hptG e
          rw [hpe, he] at hq
          exact disjoint_left.1 (hGd hi) hy hq
        · exact disjoint_left.1 (hGd hi) hy h'.1
  have hAB : ∀ k, ∀ z ∈ N₁ k, (Θ k z ∈ A ↔ z ∈ sheet) ∧ (Θ k z ∈ B ↔ z ∈ sheet') :=
    fun k z hz => by
    rw [← (hm k).mem_core_iff z hz.1, ← (hm k).mem_core_iff' z hz.1]
    constructor
    · refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨_, h⟩⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      by_cases hii : i = ia k
      · exact hii ▸ hi
      · exact absurd (Or.inl (mem_iUnion.2 ⟨⟨i, hii⟩, hi⟩)) hz.2.2
    · refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨_, h⟩⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      by_cases hjj : j = jb k
      · exact hjj ▸ hj
      · exact absurd (Or.inr (mem_iUnion.2 ⟨⟨j, hjj⟩, hj⟩)) hz.2.2
  have hoff : ∀ k, ∀ z ∈ N₁ k, Θ k z ∈ S ↔ z ∉ sheet ∪ sheet' := fun k z hz => by
    rw [hS, Set.mem_sdiff, mem_union, mem_union, (hAB k z hz).1, (hAB k z hz).2]
    exact ⟨fun h => h.2, fun h => ⟨hz.2.1, h⟩⟩
  -- the meridians are good
  have hodd : ∀ i j, Odd {x : S2 | F i (x, 0) ∈ sphereCore (G j)}.ncard ↔ i = j := fun i j => by
    have hset : {x : S2 | F i (x, 0) ∈ sphereCore (G j)} = planeChart (o i) '' ↑(P i j) := by
      ext x
      constructor
      · intro hx
        have hne : x ≠ -o i := fun he => ho i (he ▸ mem_iUnion.2 ⟨j, hx⟩)
        refine ⟨planeCoord (o i) x, (hP i j _).1 ?_, planeChart_planeCoord hne⟩
        rwa [chartTube_zero, planeChart_planeCoord hne]
      · rintro ⟨z, hz, rfl⟩
        have := (hP i j z).2 hz
        rwa [chartTube_zero] at this
    rw [hset, ncard_image_of_injective _ (injective_planeChart _), ncard_coe_finset]
    have hpar' : (((∑ z ∈ P i j, planeSign (D i j z)) : ℤ) : ZMod 2) = ((P i j).card : ZMod 2) := by
      push_cast
      rw [Finset.sum_congr rfl fun z _ => show ((planeSign (D i j z) : ℤ) : ZMod 2) = 1 by
        unfold planeSign; split_ifs <;> decide]
      simp
    rw [← ZMod.natCast_eq_one_iff_odd, ← hpar']
    by_cases hij : i = j
    · rcases Int.natAbs_eq_iff.1 ((hsum' i j).1 hij) with h | h <;> rw [h] <;>
        simp [hij]
    · rw [(hsum' i j).2 hij]
      simp [hij]
  have hgood : IsSpinOn X.orientation S → ∀ y ∈ B, y ∉ A → IsSpinNear X S y :=
    fun hsp y hy hyA => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hy
    exact isSpinNear_of_odd_crossings hF hFd hG hGd hO hFO hGO hS hsp
      (fun i j => (hFfin i).subset fun x hx => mem_iUnion.2 ⟨j, hx⟩) hcrs hodd hj
      fun i hi => hyA (mem_iUnion.2 ⟨i, hi⟩)
  have hmid : ((Complex.I : ℂ), (0 : ℂ)) ∈ whitneyEdge ×ˢ ({0} : Set ℂ) :=
    ⟨⟨⟨by simp, by simp⟩, Or.inr (by simp)⟩, rfl⟩
  have hgen : ∀ k, ∃ (Φ : ℂ × ℂ → X.carrier) (U N : Set (ℂ × ℂ)),
      IsGenericModel S (F (ia k)) (G (jb k)) Φ U N ∧ Φ '' U ⊆ Θ k '' N₁ k ∧
      ∀ z ∈ whitneyEdge ×ˢ ({0} : Set ℂ), Φ z = Θ k z := fun k => by
    have hso : IsOpen S := hS ▸ hO.sdiff ((isClosed_iUnion_of_finite fun i =>
      (hF i).isClosed_core).union (isClosed_iUnion_of_finite fun j => (hG j).isClosed_core))
    obtain ⟨Φ, U, N, hΦ, himg, hed⟩ := exists_fullModel hso
      ((hm k).mono (hN₁ k) (hedge₁ k) inter_subset_left) (hoff k) fun hsp =>
      hgood hsp _ ((hAB k _ (hedge₁ k hmid)).2.2 ⟨by simp, by simp⟩) fun h => by
        have := ((hAB k _ (hedge₁ k hmid)).1.1 h).1
        simp at this
    obtain ⟨Φ', U', N', hΦ', hU, heq⟩ := exists_genericModel hΦ
    refine ⟨Φ', U', N', hΦ', ?_, fun z hz => (heq (hΦ'.edge_subset hz)).trans (hed z hz)⟩
    rw [heq.image_eq]
    exact (image_mono hU).trans himg
  choose Φ₀ U₀ M₀ hΦ₀ himg₀ hed₀ using hgen
  -- disjoint near the edges
  let Edge : κ → Set X.carrier := fun k => Φ₀ k '' (whitneyEdge ×ˢ ({0} : Set ℂ))
  have hEdge : ∀ k, IsCompact (Edge k) := fun k =>
    (isCompact_whitneyEdge.prod isCompact_singleton).image_of_continuousOn fun z hz =>
      ((hΦ₀ k).isLocalDiffeomorphAt z ((hΦ₀ k).subset ((hΦ₀ k).edge_subset hz))).contMDiffAt
        |>.continuousAt.continuousWithinAt
  have hEdged : Pairwise (Disjoint on Edge) := fun k l hkl => by
    refine disjoint_left.2 ?_
    rintro _ ⟨⟨x, y⟩, ⟨hx, rfl : y = 0⟩, rfl⟩ ⟨⟨x', y'⟩, ⟨hx', rfl : y' = 0⟩, he⟩
    rw [hed₀ k _ ⟨hx, rfl⟩, hed₀ l _ ⟨hx', rfl⟩] at he
    by_cases hc : Θ k (x, 0) ∈ A ∩ B
    · obtain ⟨e, he1, he2⟩ := hboth k x hx hc
      obtain ⟨e', he1', he2'⟩ := hboth l x' hx' (he ▸ hc)
      have := hpt ((he2.trans he.symm).trans he2'.symm)
      exact hkl (he1.symm.trans ((congrArg idx this).trans he1'))
    · rcases hcoreEdge k x hx with hk | hk <;> rcases hcoreEdge l x' hx' with hl | hl
      · have hil : ia l = ia k := by_contra fun hne =>
          disjoint_left.1 (hFd hne) hl.1 (he ▸ hk.1)
        rw [hax k x hx hk.2, hax l x' hx' hl.2, ← hψk (ia k) l hil, hil] at he
        exact hkl (congrArg Subtype.val (hψFinj _ _ _ x'.re x.re (hre x' hx') (hre x hx)
          (congrArg Prod.fst ((hF _).injective_chartTube _ he)))).symm
      · exact hc ⟨mem_iUnion.2 ⟨_, hk.1⟩, mem_iUnion.2 ⟨_, he ▸ hl.1⟩⟩
      · exact hc ⟨mem_iUnion.2 ⟨_, he ▸ hl.1⟩, mem_iUnion.2 ⟨_, hk.1⟩⟩
      · have hjl : jb l = jb k := by_contra fun hne =>
          disjoint_left.1 (hGd hne) hl.1 (he ▸ hk.1)
        rw [hpar k x hx hk.2, hpar l x' hx' hl.2, ← hψk' (jb k) l hjl, hjl] at he
        exact hkl (congrArg Subtype.val (hψGinj _ _ _ x'.re x.re (hre x' hx') (hre x hx)
          (congrArg Prod.fst ((hG _).injective_chartTube _ he)))).symm
  obtain ⟨V, hV, hEV, hVd⟩ := exists_disjoint_nhds hEdge hEdged
  let U : κ → Set (ℂ × ℂ) := fun k => U₀ k ∩ Φ₀ k ⁻¹' V k
  have hU : ∀ k, IsOpen (U k) := fun k => ContinuousOn.isOpen_inter_preimage
    (fun z hz => ((hΦ₀ k).isLocalDiffeomorphAt z ((hΦ₀ k).subset hz)).contMDiffAt.continuousAt
      |>.continuousWithinAt) (hΦ₀ k).isOpen_nhd (hV k)
  have hUiff : ∀ k, ∀ z ∈ U k, (Φ₀ k z ∈ A ↔ z ∈ sheet) ∧ (Φ₀ k z ∈ B ↔ z ∈ sheet') ∧
      Φ₀ k z ∈ O := fun k z hz => by
    obtain ⟨w, hw, he⟩ := himg₀ k ⟨z, hz.1, rfl⟩
    refine ⟨?_, ?_, he ▸ hw.2.1⟩
    · rw [← (hΦ₀ k).mem_core_iff z hz.1, ← he, (hAB k w hw).1, (hm k).mem_core_iff w hw.1]
    · rw [← (hΦ₀ k).mem_core_iff' z hz.1, ← he, (hAB k w hw).2, (hm k).mem_core_iff' w hw.1]
  -- the survivors
  have hone : ∀ i, ∃ z, (P i i : Set ℂ) \ range (Sum.elim (a₀ i i) (b₀ i i)) = {z} := fun i =>
    ncard_eq_one.1 ((hcard₀ i i).trans ((hsum' i i).1 rfl))
  choose zp hzp using hone
  let p : ι → S2 := fun i => planeChart (o i) (zp i)
  have hzpP : ∀ i, zp i ∈ P i i ∧ zp i ∉ range (Sum.elim (a₀ i i) (b₀ i i)) := fun i => by
    have := (hzp i).symm.subset (mem_singleton (zp i))
    exact this
  refine ⟨κ, inferInstance, ia, jb, Φ₀, U, fun k => U k ∪ M₀ k \ (sheet ∪ sheet'), p,
    fun k => (hΦ₀ k).shrink (hU k) inter_subset_left
      (fun z hz => ⟨(hΦ₀ k).edge_subset hz, hEV k ⟨z, hz, rfl⟩⟩),
    fun k l hkl => (hVd hkl).mono (image_subset_iff.2 fun z hz => hz.2)
      (image_subset_iff.2 fun z hz => hz.2),
    hUiff, fun k z hz h' h hsp => hgood hsp _ ((hUiff k z hz).2.1.2 h')
      fun hA => h ((hUiff k z hz).1.1 hA), fun i => ?_, ?_⟩
  · have := (hP i i (zp i)).2 (hzpP i).1
    rwa [chartTube_zero] at this
  -- the corners
  have hcornerA : ∀ k, Φ₀ k (-1, 0) = pt (Sum.inl k) ∧ Φ₀ k (1, 0) = pt (Sum.inr k) := fun k => by
    constructor
    · rw [hed₀ k _ (show ((-1 : ℂ), (0 : ℂ)) ∈ whitneyEdge ×ˢ ({0} : Set ℂ) from
        ⟨⟨⟨by norm_num, by norm_num⟩, Or.inl (by norm_num)⟩, rfl⟩), (hm k).apply_left]
      exact (chartTube_zero _ _ _).symm
    · rw [hed₀ k _ (show ((1 : ℂ), (0 : ℂ)) ∈ whitneyEdge ×ˢ ({0} : Set ℂ) from
        ⟨⟨⟨by norm_num, by norm_num⟩, Or.inl (by norm_num)⟩, rfl⟩), (hm k).apply_right]
      exact (chartTube_zero _ _ _).symm
  have hcorners : (⋃ k, Φ₀ k '' {((-1 : ℂ), (0 : ℂ)), ((1 : ℂ), (0 : ℂ))}) = range pt := by
    ext y
    simp only [mem_iUnion, image_pair, mem_insert_iff, mem_singleton_iff, mem_range]
    constructor
    · rintro ⟨k, h | h⟩
      · exact ⟨Sum.inl k, ((hcornerA k).1.symm.trans h.symm)⟩
      · exact ⟨Sum.inr k, ((hcornerA k).2.symm.trans h.symm)⟩
    · rintro ⟨k | k, h⟩
      · exact ⟨k, Or.inl (h.symm.trans (hcornerA k).1.symm)⟩
      · exact ⟨k, Or.inr (h.symm.trans (hcornerA k).2.symm)⟩
  rw [hcorners]
  ext y
  constructor
  · rintro ⟨⟨hyA, hyB⟩, hy⟩
    obtain ⟨i, ⟨x, w⟩, hw, rfl⟩ := mem_iUnion.1 hyA
    obtain rfl : w = 0 := hw
    obtain ⟨j, hj⟩ := mem_iUnion.1 hyB
    have hne : x ≠ -o i := fun he => ho i (he ▸ hyB)
    have hzP : planeCoord (o i) x ∈ P i j := (hP i j _).1 (by
      rwa [chartTube_zero, planeChart_planeCoord hne])
    have hnot : planeCoord (o i) x ∉ range (Sum.elim (a₀ i j) (b₀ i j)) := by
      rintro ⟨e, he⟩
      refine hy ⟨e.map (fun t => (⟨(i, j), t⟩ : κ)) (fun t => (⟨(i, j), t⟩ : κ)), ?_⟩
      rcases e with t | t <;>
      · show chartTube (F i) (o i) (_, 0) = _
        rw [chartTube_zero]
        simp only [Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, za, zb, ends] at he ⊢
        rw [he, planeChart_planeCoord hne]
    have hij : i = j := by
      by_contra hne'
      have h0 := hcard₀ i j
      rw [(hsum' i j).2 hne', Int.natAbs_zero,
        ncard_eq_zero ((P i j).finite_toSet.sdiff)] at h0
      exact h0.subset ⟨hzP, hnot⟩
    subst hij
    have := (hzp i).subset ⟨hzP, hnot⟩
    exact ⟨i, by simp only [p, ← mem_singleton_iff.1 this, planeChart_planeCoord hne]⟩
  · rintro ⟨i, rfl⟩
    refine ⟨⟨mem_iUnion.2 ⟨i, _, rfl, rfl⟩, mem_iUnion.2 ⟨i, ?_⟩⟩, ?_⟩
    · have := (hP i i (zp i)).2 (hzpP i).1
      rwa [chartTube_zero] at this
    · rintro ⟨e, he⟩
      have h0 : chartTube (F i) (o i) (zp i, 0) = pt e := (chartTube_zero _ _ _).trans he.symm
      have hi : ia (idx e) = i := by_contra fun hne =>
        disjoint_left.1 (hFd hne) (hptF e) (h0 ▸ ((hF i).chartTube_mem_core_iff _).2 rfl)
      have hj : jb (idx e) = i := by_contra fun hne =>
        disjoint_left.1 (hGd hne) (hptG e) (h0 ▸ (hP i i _).2 (hzpP i).1)
      have hk : ∀ k : κ, ∀ j j', ia k = j → jb k = j' → ∃ t, k = ⟨(j, j'), t⟩ := by
        rintro ⟨⟨u, v⟩, t⟩ j j' rfl rfl
        exact ⟨t, rfl⟩
      obtain ⟨t, ht⟩ := hk (idx e) i i hi hj
      refine (hzpP i).2 ?_
      rcases e with k | k <;> (simp only [idx, Sum.elim_inl, Sum.elim_inr, id_eq] at ht; subst ht)
      · exact ⟨Sum.inl t, (congrArg Prod.fst ((hF i).injective_chartTube (o i) h0)).symm⟩
      · exact ⟨Sum.inr t, (congrArg Prod.fst ((hF i).injective_chartTube (o i) h0)).symm⟩

end SimplyConnectedFour
