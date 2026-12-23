import Canon.Lemmas.Topology.ManifoldGraph.Support
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Graphs with the same support are isotopic

The parameters of two pieces of graphs that occupy the same subspace differ by a monotone change
of parameter, so the constant isotopy joins any two graphs with the same support.

## Main results

* `ManifoldGraph.exists_reparam_edge`: two edges with the same points differ by a monotone change
  of parameter of the unit interval.
* `ManifoldGraph.exists_reparam_loop`: two loops with the same points differ by a monotone change
  of parameter of the line.
* `ManifoldGraph.isotopic_of_support_eq`: graphs with the same support are isotopic.
-/

open Set Topology
open scoped Manifold ContDiff

namespace ManifoldGraph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A strictly monotone map of the unit interval onto itself is continuous there. -/
theorem continuousOn_of_strictMonoOn_image_Icc {ψ : ℝ → ℝ}
    (hm : StrictMonoOn ψ (Icc 0 1)) (hi : ψ '' Icc 0 1 = Icc 0 1) :
    ContinuousOn ψ (Icc 0 1) := by
  have h : Continuous ((hm.orderIso ψ (Icc 0 1)).trans (OrderIso.setCongr _ _ hi)) :=
    OrderIso.continuous _
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtype_val.comp h

/-- A strictly monotone or antitone map of the open unit interval onto itself extends to such a
map of the closed interval, which is continuous. -/
theorem exists_extend_Icc {φ : ℝ → ℝ} (hi : φ '' Ioo 0 1 = Ioo 0 1)
    (hm : StrictMonoOn φ (Ioo 0 1) ∨ StrictAntiOn φ (Ioo 0 1)) :
    ∃ ψ r, Reparametrizes r ψ (Icc 0 1) ∧ ψ '' Icc 0 1 = Icc 0 1 ∧
      ContinuousOn ψ (Icc 0 1) ∧ EqOn ψ φ (Ioo 0 1) := by
  wlog hmono : StrictMonoOn φ (Ioo 0 1) generalizing φ
  · have ha := hm.resolve_left hmono
    have hflip : (fun s : ℝ => 1 - s) '' Ioo 0 1 = Ioo 0 1 := by simp
    have hflip' : (fun s : ℝ => 1 - s) '' Icc 0 1 = Icc 0 1 := by simp
    have hm' : StrictMonoOn (fun t => 1 - φ t) (Ioo 0 1) := fun a ha' b hb hab => by
      have := ha ha' hb hab
      show 1 - φ a < 1 - φ b
      linarith
    obtain ⟨ψ, r, hψ, hψi, hψc, he⟩ := this (φ := fun t => 1 - φ t)
      (by rw [← image_image (fun s : ℝ => 1 - s) φ, hi, hflip]) (Or.inl hm') hm'
    refine ⟨fun t => 1 - ψ t, !r, ?_, ?_, continuousOn_const.sub hψc, fun t ht => ?_⟩
    · cases r
      · exact fun a ha' b hb hab => sub_lt_sub_left (hψ ha' hb hab) 1
      · exact fun a ha' b hb hab => sub_lt_sub_left (hψ ha' hb hab) 1
    · rw [← image_image (fun s : ℝ => 1 - s) ψ, hψi, hflip']
    · show 1 - ψ t = φ t
      rw [he ht]
      ring
  classical
  let ψ : ℝ → ℝ := fun t => if t ∈ Ioo (0 : ℝ) 1 then φ t else t
  have hin : ∀ t ∈ Ioo (0 : ℝ) 1, ψ t ∈ Ioo (0 : ℝ) 1 := fun t ht => by
    show (if t ∈ Ioo (0 : ℝ) 1 then φ t else t) ∈ _
    rw [if_pos ht]
    exact hi ▸ mem_image_of_mem φ ht
  have h0 : ψ 0 = 0 := if_neg (by simp)
  have h1 : ψ 1 = 1 := if_neg (by simp)
  have hψm : StrictMonoOn ψ (Icc 0 1) := by
    intro a ha b hb hab
    rcases eq_or_lt_of_le ha.1 with rfl | ha0 <;> rcases eq_or_lt_of_le hb.2 with rfl | hb1
    · rw [h0, h1]; exact one_pos
    · rw [h0]; exact (hin b ⟨hab, hb1⟩).1
    · rw [h1]; exact (hin a ⟨ha0, hab⟩).2
    · have ha' : a ∈ Ioo (0 : ℝ) 1 := ⟨ha0, hab.trans hb1⟩
      have hb' : b ∈ Ioo (0 : ℝ) 1 := ⟨ha0.trans hab, hb1⟩
      show (if _ then _ else _) < (if _ then _ else _)
      rw [if_pos ha', if_pos hb']
      exact hmono ha' hb' hab
  have hψi : ψ '' Icc 0 1 = Icc 0 1 := by
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨t, ht, rfl⟩
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · rw [h0]; exact ht
      rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · rw [h1]; exact ht
      exact Ioo_subset_Icc_self (hin t ⟨ht0, ht1⟩)
    · rcases eq_or_lt_of_le hy.1 with rfl | hy0
      · exact ⟨0, hy, h0⟩
      rcases eq_or_lt_of_le hy.2 with rfl | hy1
      · exact ⟨1, hy, h1⟩
      obtain ⟨t, ht, rfl⟩ := hi.symm.subset ⟨hy0, hy1⟩
      exact ⟨t, Ioo_subset_Icc_self ht, if_pos ht⟩
  exact ⟨ψ, false, hψm, hψi, continuousOn_of_strictMonoOn_image_Icc hψm hψi,
    fun t ht => if_pos ht⟩

variable [T2Space M]

/-- Two edges with the same points differ by a monotone change of parameter. -/
theorem exists_reparam_edge {Γ Γ' : ManifoldGraph I M} (hV : Γ.V = Γ'.V) (i : Fin Γ.nE)
    (i' : Fin Γ'.nE) (h : Γ'.edge i' '' Icc 0 1 = Γ.edge i '' Icc 0 1) :
    ∃ r, Γ.CarriesOnto Γ' id (Sum.inl i) (Sum.inl i') r := by
  have hnV : ∀ t ∈ Ioo (0 : ℝ) 1, Γ.edge i t ∉ Γ'.V := fun t ht hm =>
    Γ.edge_notMem i ht (Or.inl (hV ▸ hm))
  have hnV' : ∀ t ∈ Ioo (0 : ℝ) 1, Γ'.edge i' t ∉ Γ.V := fun t ht hm =>
    Γ'.edge_notMem i' ht (Or.inl (hV ▸ hm))
  have hex : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ s ∈ Ioo (0 : ℝ) 1, Γ'.edge i' s = Γ.edge i t := by
    intro t ht
    obtain ⟨s, hs, hst⟩ := h.symm.subset (mem_image_of_mem _ (Ioo_subset_Icc_self ht))
    have hmem : Γ'.edge i' s ∈ Γ'.path (Sum.inl i') '' Γ'.dom (Sum.inl i') \ Γ'.V :=
      ⟨⟨s, hs, rfl⟩, hst ▸ hnV t ht⟩
    obtain ⟨s', hs', hs''⟩ := (Γ'.path_image_cellInterior _).subset hmem
    exact ⟨s', hs', hs''.trans hst⟩
  choose! φ hφ hφe using hex
  have hinj : InjOn φ (Ioo 0 1) := fun a ha b hb hab => (Γ.edge_eq_edge ha
    (Ioo_subset_Icc_self hb) (by rw [← hφe a ha, ← hφe b hb, hab])).2
  have himg : φ '' Ioo 0 1 = Ioo 0 1 := by
    refine Subset.antisymm (image_subset_iff.2 hφ) fun s hs => ?_
    obtain ⟨t, ht, hts⟩ := h.subset (mem_image_of_mem _ (Ioo_subset_Icc_self hs))
    have hmem : Γ.edge i t ∈ Γ.path (Sum.inl i) '' Γ.dom (Sum.inl i) \ Γ.V :=
      ⟨⟨t, ht, rfl⟩, hts ▸ hnV' s hs⟩
    obtain ⟨t', ht', ht''⟩ := (Γ.path_image_cellInterior _).subset hmem
    refine ⟨t', ht', (Γ'.edge_eq_edge (i := i') (i' := i') (hφ t' ht')
      (Ioo_subset_Icc_self hs) ?_).2⟩
    exact (hφe t' ht').trans (ht''.trans hts)
  have hcont : ContinuousOn φ (Ioo 0 1) := by
    rw [continuousOn_iff_isClosed]
    intro C hC
    have hcl : IsClosed (Γ'.edge i' '' (Icc 0 1 ∩ C)) :=
      ((isCompact_Icc.inter_right hC).image_of_continuousOn
        ((Γ'.continuousOn_edge i').mono inter_subset_left)).isClosed
    obtain ⟨u, hu, hu'⟩ := continuousOn_iff_isClosed.1
      ((Γ.continuousOn_edge i).mono Ioo_subset_Icc_self) _ hcl
    refine ⟨u, hu, Set.ext fun t => ⟨fun ⟨htC, ht⟩ => ?_, fun htu => ?_⟩⟩
    · exact hu'.subset ⟨⟨φ t, ⟨Ioo_subset_Icc_self (hφ t ht), htC⟩, hφe t ht⟩, ht⟩
    · obtain ⟨⟨s, ⟨hs, hsC⟩, hst⟩, ht⟩ := hu'.symm.subset htu
      have := (Γ'.edge_eq_edge (hφ t ht) hs ((hφe t ht).trans hst.symm)).2
      exact ⟨mem_preimage.2 (this ▸ hsC), ht⟩
  obtain ⟨ψ, r, hψ, hψi, hψc, hψe⟩ :=
    exists_extend_Icc himg (hcont.strictMonoOn_of_injOn_Ioo one_pos hinj)
  refine ⟨r, ψ, hψ, hψi, fun t ht => ?_⟩
  show Γ.edge i t = Γ'.edge i' (ψ t)
  refine Set.EqOn.of_subset_closure (s := Ioo (0 : ℝ) 1) (g := fun x => Γ'.edge i' (ψ x))
    (fun x hx => ?_)
    (Γ.continuousOn_edge i) ?_ Ioo_subset_Icc_self (closure_Ioo zero_ne_one).symm.subset ht
  · show Γ.edge i x = Γ'.edge i' (ψ x)
    rw [hψe hx, hφe x hx]
  · exact (Γ'.continuousOn_edge i').comp hψc fun x hx => hψi.subset (mem_image_of_mem ψ hx)

/-- Two loops with the same points differ by a monotone change of parameter. -/
theorem exists_reparam_loop {Γ Γ' : ManifoldGraph I M} (j : Fin Γ.nC) (j' : Fin Γ'.nC)
    (h : Γ'.loop j' '' univ = Γ.loop j '' univ) :
    ∃ r, Γ.CarriesOnto Γ' id (Sum.inr j) (Sum.inr j') r := by
  let p : AddCircle (1 : ℝ) → M := (Γ'.periodic_loop j').lift
  have hp : Continuous p :=
    (isQuotientMap_quotient_mk'.continuous_iff).2 (Γ'.contMDiff_loop j').continuous
  have hpi : Function.Injective p := by
    intro a b hab
    induction a using QuotientAddGroup.induction_on with
    | _ a =>
      induction b using QuotientAddGroup.induction_on with
      | _ b =>
        obtain ⟨n, rfl⟩ := (Γ'.loop_eq_loop hab).2
        refine (QuotientAddGroup.eq).2 ⟨-n, ?_⟩
        simp
  have hmem : ∀ t, Γ.loop j t ∈ range p := fun t => by
    obtain ⟨s, -, hs⟩ := h.symm.subset (mem_image_of_mem _ (mem_univ t))
    exact ⟨s, hs⟩
  let e := (hp.isClosedEmbedding hpi).isEmbedding.toHomeomorph
  let g : ℝ → AddCircle (1 : ℝ) := fun t => e.symm ⟨Γ.loop j t, hmem t⟩
  have hg : Continuous g :=
    e.symm.continuous.comp ((Γ.contMDiff_loop j).continuous.subtype_mk _)
  have hgp : ∀ t, p (g t) = Γ.loop j t := fun t =>
    congrArg Subtype.val (e.apply_symm_apply ⟨Γ.loop j t, hmem t⟩)
  obtain ⟨s₀, hs₀⟩ := QuotientAddGroup.mk_surjective (g 0)
  have hcov := AddCircle.isCoveringMap_coe (1 : ℝ)
  obtain ⟨F, ⟨-, hFp⟩, -⟩ := hcov.existsUnique_continuousMap_lifts
    ⟨g, hg⟩ 0 s₀ hs₀
  have hF : ∀ t, Γ'.loop j' (F t) = Γ.loop j t := fun t => by
    rw [← hgp t, ← show ((F t : ℝ) : AddCircle (1 : ℝ)) = g t from congrFun hFp t]
    rfl
  have hd : ∀ t, ∃ n : ℤ, F (t + 1) - F t = n := fun t => by
    obtain ⟨n, hn⟩ := (Γ'.loop_eq_loop ((hF (t + 1)).trans
      ((Γ.periodic_loop j t).trans (hF t).symm))).2
    exact ⟨n, by rw [hn]; ring⟩
  have hk : ∃ k : ℤ, ∀ t, F (t + 1) - F t = k := by
    choose n hn using hd
    have hn' : n = fun t => n 0 := by
      have hc : Continuous n := by
        refine (Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff).2 ?_
        have hF' : Continuous fun t => F (t + 1) - F t := by fun_prop
        exact hF'.congr hn
      exact funext fun t => PreconnectedSpace.constant inferInstance hc
    exact ⟨n 0, fun t => by rw [hn t, congrFun hn' t]⟩
  obtain ⟨k, hk⟩ := hk
  have hkn : ∀ (n : ℤ) t, F (t + n) = F t + n * k := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ m ih =>
      intro t
      push_cast at ih ⊢
      have := hk (t + m)
      rw [ih t] at this
      rw [show t + ((m : ℝ) + 1) = t + m + 1 by ring]
      linarith
    | pred m ih =>
      intro t
      push_cast at ih ⊢
      have := hk (t + (-m - 1))
      rw [show t + (-(m : ℝ) - 1) + 1 = t + -m by ring, ih t] at this
      linarith
  have hII : ∀ a b, F a = F b → ∃ n : ℤ, b = a + n ∧ (n : ℝ) * k = 0 := by
    intro a b hab
    obtain ⟨n, hn⟩ := (Γ.loop_eq_loop ((hF b).symm.trans
      ((congrArg (Γ'.loop j') hab.symm).trans (hF a)))).2
    refine ⟨n, hn, ?_⟩
    have := hkn n a
    rw [← hn, ← hab] at this
    linarith
  have hk0 : k ≠ 0 := by
    intro h0
    subst h0
    have h01 : F 1 = F 0 := by have := hk 0; simp at this; linarith
    have hinj : InjOn F (Ico 0 1) := fun a ha b hb hab => by
      obtain ⟨n, hn, -⟩ := hII a b hab
      have h1 : |(n : ℝ)| < 1 := by
        rw [abs_lt]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
      have : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
      simp [this] at hn
      exact hn.symm
    have hm : F (1 / 2) ≠ F 0 := fun hh => by
      have := hinj ⟨by norm_num, by norm_num⟩ ⟨le_rfl, one_pos⟩ hh
      norm_num at this
    have hy : (F 0 + F (1 / 2)) / 2 ∈ uIcc (F 0) (F (1 / 2)) := by
      rcases le_total (F 0) (F (1 / 2)) with hle | hle
      · rw [uIcc_of_le hle]; constructor <;> linarith
      · rw [uIcc_of_ge hle]; constructor <;> linarith
    obtain ⟨a, ha, hay⟩ := intermediate_value_uIcc F.continuous.continuousOn hy
    have hy' : (F 0 + F (1 / 2)) / 2 ∈ uIcc (F (1 / 2)) (F 1) := by rwa [h01, uIcc_comm]
    obtain ⟨b, hb, hby⟩ := intermediate_value_uIcc F.continuous.continuousOn hy'
    rw [uIcc_of_le (by norm_num)] at ha hb
    rcases eq_or_lt_of_le hb.2 with rfl | hb1
    · exact hm (by linarith)
    have hab : a = b := hinj ⟨ha.1, by linarith [ha.2]⟩ ⟨by linarith [hb.1], hb1⟩
      (hay.trans hby.symm)
    have ha2 : a = 1 / 2 := le_antisymm ha.2 (hab ▸ hb.1)
    subst ha2
    exact hm (by linarith)
  have hinj : Function.Injective F := fun a b hab => by
    obtain ⟨n, hn, hnk⟩ := hII a b hab
    have : (n : ℝ) = 0 := by
      rcases mul_eq_zero.1 hnk with h' | h'
      · exact h'
      · exact absurd (by exact_mod_cast h') hk0
    simp [this] at hn
    exact hn.symm
  have hsurj : Function.Surjective F := by
    intro y
    have hkpos : (0 : ℝ) < |(k : ℝ)| := by positivity
    obtain ⟨N, hN⟩ := exists_nat_gt (|y - F 0| / |(k : ℝ)|)
    rw [div_lt_iff₀ hkpos] at hN
    have e1 := hkn N 0
    have e2 := hkn (-N) 0
    rw [zero_add] at e1 e2
    push_cast at e1 e2
    have hy : y ∈ uIcc (F (-(N : ℝ))) (F N) := by
      rw [e1, e2, mem_uIcc]
      rcases abs_lt.1 hN with ⟨l, u⟩
      rcases le_total 0 (k : ℝ) with hs | hs
      · rw [abs_of_nonneg hs] at l u; left; constructor <;> linarith
      · rw [abs_of_nonpos hs] at l u; right; constructor <;> linarith
    obtain ⟨t, -, ht⟩ := intermediate_value_uIcc F.continuous.continuousOn hy
    exact ⟨t, ht⟩
  have himg : F '' univ = univ := image_univ_of_surjective hsurj
  rcases F.continuous.strictMono_of_inj hinj with hm | hm
  · exact ⟨false, F, fun a _ b _ hab => hm hab, himg, fun t _ => (hF t).symm⟩
  · exact ⟨true, F, fun a _ b _ hab => hm hab, himg, fun t _ => (hF t).symm⟩

/-- Graphs with the same support are isotopic, by the constant isotopy. -/
theorem isotopic_of_support_eq {Γ Γ' : ManifoldGraph I M} (h : Γ.support = Γ'.support) :
    Γ.Isotopic Γ' := by
  obtain ⟨σ, hσ⟩ := exists_equiv_image_path_eq_of_support_eq h
  have key : ∀ c, ∃ r, Γ.CarriesOnto Γ' id c (σ c) r := by
    intro c
    obtain ⟨himg, hleft⟩ := hσ c
    rcases c with i | j
    · obtain ⟨i', hi'⟩ := Sum.isLeft_iff.1 hleft
      rw [hi'] at himg ⊢
      exact exists_reparam_edge (V_eq_of_support_eq h) i i' himg
    · rcases hc : σ (Sum.inr j) with i' | j'
      · rw [hc] at hleft; simp at hleft
      · rw [hc] at himg
        exact exists_reparam_loop j j' himg
  choose rev hrev using key
  exact ⟨{ toFun := fun _ => Homeomorph.refl M
           continuous_uncurry := continuous_snd
           toFun_zero := rfl
           fix_boundary := fun _ _ _ => rfl
           image_V := (image_id _).trans (V_eq_of_support_eq h)
           σ := σ
           rev := rev
           reparam := hrev }⟩

end ManifoldGraph
