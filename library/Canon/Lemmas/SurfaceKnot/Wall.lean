/-
The state sum of a family in general position does not change.
-/
import Canon.Lemmas.SurfaceKnot.TripleTrivial
import Canon.Lemmas.SurfaceKnot.TripleWeight
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The state sum of a family in general position

Near every time of a family in general position the product of the weights of the triple points
is, for each colouring, one value at all regular times.  Hence, where regular times are dense, the
state sums at two regular times agree.

## Main results

* `SurfaceKnot.Family.IsGenericAt.exists_eventually_prod_eq`: the product near one time.
* `SurfaceKnot.Family.Ambient.stateSum_eq`: the state sums at two regular times agree.
-/

noncomputable section

open Set Filter Topology Quandles

namespace SurfaceKnot

namespace Family

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] {A : Atlas M}
  {e : Family A} {t R : ℝ} {X : Type*} [Quandle X] [Nonempty X] {G : Type*} [CommGroup G]
  {θ : X → X → X → G} (H : e.Ambient) {J : Set ℝ} (hJ : Convex ℝ J) (hbelow : e.IsBelow J R)

include H hJ hbelow

/-- **Near a time in general position** the product of the weights is one value at all regular
times. -/
theorem IsGenericAt.exists_eventually_prod_eq (hgen : e.IsGenericAt t) (ht : t ∈ J)
    (hθ : Quandle.IsThreeCocycle θ) :
    ∃ c : e.Colouring t R X → G, ∀ᶠ τ in 𝓝 t, ∀ hτ : τ ∈ J, e.IsRegularAt τ →
      ∀ K : e.Colouring t R X,
        ∏ᶠ p ∈ e.triples τ, e.tripleWeight θ (H.moveColouring hJ hbelow ht hτ K) p = c K := by
  classical
  let P : ℝ × (Fin 3 → M) → Prop := fun z => e.IsRegularAt z.1 → z.2 ∈ e.triples z.1 →
    ∀ (K : e.Colouring z.1 R X), (∀ d, e.level z.1 d ≤ R) → e.tripleWeight θ K z.2 = 1
  let F : Set (Fin 3 → M) := {s | ¬ ∀ᶠ z in 𝓝 (t, s), P z}
  have hFcl : IsClosed F := by
    have : F = ((fun s => (t, s)) ⁻¹' interior {z | P z})ᶜ := by
      ext s
      simp only [F, mem_compl_iff, mem_preimage, mem_interior_iff_mem_nhds, Set.mem_ofPred_eq]
      exact Iff.rfl
    rw [this]
    exact (isOpen_interior.preimage (Continuous.prodMk_right t)).isClosed_compl
  have hFtr : F ⊆ e.triples t := fun s hs => by
    by_contra h
    exact hs ((hgen.eventually_tripleWeight_eq_one (X := X) hθ.1 h).mono
      fun z hz hreg hm K hK => hz hreg hm K hK)
  have hFfin : F.Finite := by
    obtain ⟨T, hT, hcov⟩ := hFcl.isCompact.elim_nhds_subcover
      (fun s => {p | p ∈ e.triples t → p = s})
      fun s hs => hgen.eventually_triples_eq (hFtr hs)
    refine T.finite_toSet.subset fun p hp => ?_
    obtain ⟨s, hs, hps⟩ := mem_iUnion₂.1 (hcov hp)
    exact (hps (hFtr hp)).symm ▸ hs
  set I := (hFfin.image fun s => e.shadow t (s 0)).toFinset
  have hI : ∀ x ∈ I, ∃ s ∈ F, e.shadow t (s 0) = x := fun x hx =>
    (Set.mem_image _ _ _).1 ((hFfin.image _).mem_toFinset.1 hx)
  choose rep hrep hrepx using hI
  choose S hS U hU hval using fun (x : E3) (hx : x ∈ I) =>
    IsGenericAt.exists_fibreValue (θ := θ) (X := X) H hJ hbelow ht hgen hθ (hFtr (hrep x hx))
  set all := I.attach.biUnion fun x => S x.1 x.2
  have hall : ∀ x : I, ∀ s ∈ S x.1 x.2, e.shadow t (s 0) = x.1 := fun x s hs =>
    (((hS x.1 x.2) s).1 hs).2.trans (hrepx x.1 x.2)
  have hFall : ∀ s ∈ F, s ∈ all := fun s hs => by
    have hx : e.shadow t (s 0) ∈ I := (hFfin.image _).mem_toFinset.2 ⟨s, hs, rfl⟩
    exact Finset.mem_biUnion.2 ⟨⟨_, hx⟩, Finset.mem_attach _ _,
      ((hS _ hx) s).2 ⟨hFtr hs, (hrepx _ hx).symm⟩⟩
  obtain ⟨O, hO, hOdisj⟩ := all.finite_toSet.t2_separation
  let V : (Fin 3 → M) → Set (Fin 3 → M) := fun s =>
    O s ∩ ⋂ x : I, {p | s ∈ S x.1 x.2 → p ∈ U x.1 x.2 s}
  have hV : ∀ s, V s ∈ 𝓝 s := fun s => by
    refine inter_mem ((hO s).2.mem_nhds (hO s).1) (iInter_mem.2 fun x => ?_)
    by_cases hs : s ∈ S x.1 x.2
    · exact Filter.mem_of_superset (hU x.1 x.2 s hs) fun p hp _ => hp
    · exact Filter.univ_mem' fun p h => absurd h hs
  choose c hc using fun x : I => hval x.1 x.2 V fun s hs =>
    ⟨hV s, fun p hp => mem_iInter.1 hp.2 x hs⟩
  refine ⟨fun K => ∏ x ∈ I.attach, c x K, ?_⟩
  have hrest : ∀ᶠ τ in 𝓝 t, ∀ p ∈ (⋃ s ∈ all, interior (V s))ᶜ, P (τ, p) := by
    refine (isOpen_biUnion fun s _ => isOpen_interior).isClosed_compl.isCompact
      |>.eventually_forall_of_forall_eventually fun s hs => ?_
    by_contra hsF
    exact hs (mem_biUnion (hFall s hsF) (mem_interior_iff_mem_nhds.2 (hV s)))
  filter_upwards [hrest, eventually_all.2 hc] with τ hτ hτc hτJ hreg K
  set f := e.tripleWeight θ (H.moveColouring hJ hbelow ht hτJ K)
  have hfin : ∀ s ∈ all, (e.triples τ ∩ V s).Finite := fun s hs => by
    obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.1 hs
    exact (hτc x hτJ hreg K).1 s hx
  have hdisj : (all : Set (Fin 3 → M)).PairwiseDisjoint fun s => e.triples τ ∩ V s :=
    hOdisj.mono fun s => inter_subset_right.trans inter_subset_left
  have hcut : ∏ᶠ p ∈ e.triples τ, f p =
      ∏ᶠ p ∈ ⋃ s ∈ (all : Set (Fin 3 → M)), (e.triples τ ∩ V s), f p := by
    refine finprod_mem_inter_mulSupport_eq' _ _ _ fun p hp => ⟨fun h => ?_, fun h => ?_⟩
    · by_contra hout
      refine hp (hτ p (fun hin => hout ?_) hreg h _ (hbelow τ hτJ))
      obtain ⟨s, hs, hps⟩ := mem_iUnion₂.1 hin
      exact mem_iUnion₂.2 ⟨s, hs, h, interior_subset hps⟩
    · obtain ⟨s, -, hps⟩ := mem_iUnion₂.1 h
      exact hps.1
  rw [hcut, finprod_mem_biUnion hdisj all.finite_toSet hfin, finprod_mem_coe_finset,
    Finset.prod_biUnion]
  · exact Finset.prod_congr rfl fun x _ => (hτc x hτJ hreg K).2
  · intro x _ y _ hxy
    refine Finset.disjoint_left.2 fun s hsx hsy => hxy (Subtype.ext ?_)
    rw [← hall x s hsx, hall y s hsy]

omit hbelow hJ in
/-- **Invariance along a family in general position**: where regular times are dense, the state
sums at the two regular ends of the unit interval agree. -/
theorem Ambient.stateSum_eq (hbelow : e.IsBelow (Icc 0 1) R)
    (hgen : ∀ τ ∈ Icc (0 : ℝ) 1, e.IsGenericAt τ) (hdense : Dense {τ | e.IsRegularAt τ})
    (hθ : Quandle.IsThreeCocycle θ) (hr₀ : e.IsRegularAt 0) (hr₁ : e.IsRegularAt 1) :
    e.stateSum θ 0 R (X := X) = e.stateSum θ 1 R (X := X) := by
  have hJ := (convex_Icc (0 : ℝ) 1 : Convex ℝ (Icc (0 : ℝ) 1))
  have h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  choose c hc using fun τ : Icc (0 : ℝ) 1 =>
    IsGenericAt.exists_eventually_prod_eq (θ := θ) (X := X) H hJ hbelow (hgen τ τ.2) τ.2 hθ
  have hmove : ∀ {a b τ : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
      (hτ : τ ∈ Icc (0 : ℝ) 1) (K : e.Colouring a R X),
      H.moveColouring hJ hbelow hb hτ (H.moveColouring hJ hbelow ha hb K) =
        H.moveColouring hJ hbelow ha hτ K := fun {a b τ} ha hb hτ K => Colouring.ext (funext fun γ =>
    K.joined _ _ (H.joined_transfer_transfer hJ hbelow hτ hb ha γ))
  have hself : ∀ {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (K : e.Colouring a R X),
      H.moveColouring hJ hbelow ha ha K = K := fun {a} ha K =>
    Colouring.ext (funext fun γ => K.joined _ _ (H.joined_transfer_self hJ hbelow ha γ))
  -- the value of one colouring
  have hval : ∀ K : e.Colouring 0 R X,
      ∏ᶠ p ∈ e.triples 0, e.tripleWeight θ K p =
        ∏ᶠ p ∈ e.triples 1, e.tripleWeight θ (H.moveColouring hJ hbelow h₀ h₁ K) p := by
    intro K
    have := Subtype.preconnectedSpace (isPreconnected_Icc (a := (0 : ℝ)) (b := 1))
    let g : Icc (0 : ℝ) 1 → G := fun τ => c τ (H.moveColouring hJ hbelow h₀ τ.2 K)
    have hg : IsLocallyConstant g := (IsLocallyConstant.iff_eventually_eq g).2 fun τ => by
      filter_upwards [(continuous_subtype_val.tendsto τ).eventually (hc τ).eventually_nhds]
        with σ hσ
      obtain ⟨U, hU, hUo, hσU⟩ := eventually_nhds_iff.1 (hσ.and (hc σ))
      have hne : (U ∩ Ioo 0 1).Nonempty := by
        have : (σ : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
          rw [closure_Ioo zero_ne_one]; exact σ.2
        exact mem_closure_iff.1 this U hUo hσU
      obtain ⟨r, ⟨hrU, hr⟩, hrr⟩ := hdense.exists_mem_open (hUo.inter isOpen_Ioo) hne |>.imp
        fun r hr => And.symm hr
      have e1 := (hU r hrU).1 (Ioo_subset_Icc_self hr) hrr (H.moveColouring hJ hbelow h₀ τ.2 K)
      have e2 := (hU r hrU).2 (Ioo_subset_Icc_self hr) hrr (H.moveColouring hJ hbelow h₀ σ.2 K)
      rw [hmove] at e1 e2
      exact e2.symm.trans e1
    have e0 := (hc ⟨0, h₀⟩).self_of_nhds h₀ hr₀ (H.moveColouring hJ hbelow h₀ h₀ K)
    have e1 := (hc ⟨1, h₁⟩).self_of_nhds h₁ hr₁ (H.moveColouring hJ hbelow h₀ h₁ K)
    rw [hmove, hself] at e0
    rw [hmove] at e1
    rw [e0, e1]
    have := hg.apply_eq_of_preconnectedSpace ⟨0, h₀⟩ ⟨1, h₁⟩
    simpa only [g, hself] using this
  refine finsum_eq_of_bijective (H.colouringEquiv hJ hbelow h₀ h₁)
    (H.colouringEquiv hJ hbelow h₀ h₁).bijective fun K => ?_
  rw [hval]
  rfl

end Family

end SurfaceKnot
