import Canon.Other.Proofs.Lemmas.Manifold.ClopenSignature
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.PlaneTurn
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.ChainsWithin

/-!
# The cup form of cocycles localised in boxes

Let disjoint boxes, each a copy of four-space with two coordinate planes through the centre, the
core and the cocore, be given in a space covered by open sets `U` and `V`, the cores missing `V`
and the cocores closed in `U`. If a relative cocycle `x` vanishes on `V` and is in each box a
multiple of the cocycle of the core up to a coboundary vanishing on `V`, and a cocycle `y` is on
`U` the combination of the cocycles of the cocores up to a coboundary, then the value of `x ⌣ y` on
a chain of degree one at the centres is the sum of the products of the multipliers.

## Main results

* `Canon.cupEvaluation_iterate_subdivideChain`
* `Canon.cupEvaluation_eq_sum_of_boxes`
-/

noncomputable section

open Set Filter Topology

namespace Canon

open BoxCochain

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-! ### Subdivision and naturality -/

theorem iterate_subdivideChain_pushChain (f : C(X, Y)) (c : singularChains X n) (r : ℕ) :
    (subdivideChain Y n)^[r] (pushChain f n c) = pushChain f n ((subdivideChain X n)^[r] c) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
      subdivideChain_pushChain]

/-- The product of relative cocycles does not change when the chain is subdivided. -/
theorem cupEvaluation_iterate_subdivideChain {A : Set X} {a b : SingularSimplex X 2 → ℝ}
    (ha : a ∈ relativeTwoCocycles A) (hb : b ∈ relativeTwoCocycles A) {c : singularChains X 4}
    (hc : singularBoundary X 3 c ∈ chainsWithin A 3) (r : ℕ) :
    cupEvaluation ((subdivideChain X 4)^[r] c) a b = cupEvaluation c a b := by
  induction r with
  | zero => rfl
  | succ r ih =>
    set e := (subdivideChain X 4)^[r] c with he
    have hT : chainHomotopy X 3 (singularBoundary X 3 e) ∈ chainsWithin A 4 := by
      have : singularBoundary X 3 e ∈ chainsWithin A 3 := by
        rw [he, singularBoundary_iterate_subdivideChain]
        exact iterate_subdivideChain_mem_chainsWithin hc r
      refine map_mem_of_mem_chainsOf _ (fun σ hσ => ?_) this
      rw [chainHomotopy_toChain]
      exact pushChain_mem σ (fun t => hσ ⟨t, rfl⟩) _
    have h := congrArg (fun z => cupEvaluation z a b) (singularBoundary_chainHomotopy (k := 3) e)
    replace h : _ = _ := (cupEvaluation_add _ _ _ _).symm.trans h
    rw [cupEvaluation_singularBoundary ha hb, cupEvaluation_eq_zero_of_mem ha b hT, zero_add] at h
    have hsub : cupEvaluation (e - subdivideChain X 4 e) a b =
        cupEvaluation e a b - cupEvaluation (subdivideChain X 4 e) a b :=
      map_sub (evalChain (cupTwoTwo a b)) _ _
    rw [Function.iterate_succ_apply', ← ih]
    linarith [hsub.symm.trans h.symm]

/-! ### Cochains of a box -/

open scoped Classical in
/-- A cochain of `X` carried along `β` into `Y`, zero on the simplices not in the image. -/
def boxPullback (β : C(X, Y)) (a : SingularSimplex X n → ℝ) (σ : SingularSimplex Y n) : ℝ :=
  if h : ∃ τ, β.comp τ = σ then a h.choose else 0

theorem boxPullback_comp {β : C(X, Y)} (hβ : Function.Injective β) (a : SingularSimplex X n → ℝ)
    (τ : SingularSimplex X n) : boxPullback β a (β.comp τ) = a τ := by
  have h : ∃ τ', β.comp τ' = β.comp τ := ⟨τ, rfl⟩
  rw [boxPullback, dif_pos h]
  exact congrArg a (ContinuousMap.ext fun t => hβ (DFunLike.congr_fun h.choose_spec t))

theorem boxPullback_eq_zero {β : C(X, Y)} {a : SingularSimplex X n → ℝ} {σ : SingularSimplex Y n}
    (h : ∀ τ, β.comp τ = σ → a τ = 0) : boxPullback β a σ = 0 := by
  rw [boxPullback]
  split_ifs with h'
  exacts [h _ h'.choose_spec, rfl]

/-- The cocycle of a plane in a box vanishes on the simplices missing the plane. -/
theorem boxPullback_planeCocycle_eq_zero {β : C(X, Y)} {a : C(X, ℂ)} {σ : SingularSimplex Y 2}
    (h : Disjoint (range σ) (β '' {w | a w = 0})) : boxPullback β (planeCocycle a) σ = 0 :=
  boxPullback_eq_zero fun τ hτ => planeCocycle_eq_zero fun t ht =>
    disjoint_left.1 h ⟨t, rfl⟩ ⟨τ t, ht, DFunLike.congr_fun hτ t⟩

/-- A simplex in the image of an embedding is carried there. -/
theorem exists_comp_eq {β : C(X, Y)} (hβ : IsEmbedding β) {σ : SingularSimplex Y n}
    (h : range σ ⊆ range β) : ∃ τ, β.comp τ = σ :=
  ⟨⟨fun t => hβ.toHomeomorph.symm ⟨σ t, h ⟨t, rfl⟩⟩,
      hβ.toHomeomorph.symm.continuous.comp (σ.continuous.subtype_mk _)⟩,
    ContinuousMap.ext fun t =>
      congrArg Subtype.val (hβ.toHomeomorph.apply_symm_apply ⟨σ t, h ⟨t, rfl⟩⟩)⟩

open scoped Classical in
/-- The part of a chain in the image of an embedding, read in the domain. -/
def liftChain {β : C(X, Y)} (hβ : IsEmbedding β) (n : ℕ) :
    singularChains Y n →+ singularChains X n :=
  evalChain fun σ => if h : range σ ⊆ range β then
    SingularSimplex.toChain (exists_comp_eq hβ h).choose else 0

theorem liftChain_pushChain {β : C(X, Y)} (hβ : IsEmbedding β) (c : singularChains X n) :
    liftChain hβ n (pushChain β n c) = c :=
  DFunLike.congr_fun (singularChains_addHom_ext
    (f := (liftChain hβ n).comp (pushChain β n)) (g := AddMonoidHom.id _) fun τ => by
    have h : range (β.comp τ) ⊆ range β := range_comp_subset_range τ β
    rw [AddMonoidHom.comp_apply, pushChain_toChain, liftChain, evalChain_toChain, dif_pos h]
    exact congrArg SingularSimplex.toChain (ContinuousMap.ext fun t =>
      hβ.injective (DFunLike.congr_fun (exists_comp_eq hβ h).choose_spec t))) c

theorem pushChain_liftChain {β : C(X, Y)} (hβ : IsEmbedding β) {c : singularChains Y n}
    (hc : c ∈ chainsWithin (range β) n) : pushChain β n (liftChain hβ n c) = c := by
  refine chainsOf_le (H := ((pushChain β n).comp (liftChain hβ n)).eqLocus (AddMonoidHom.id _))
    (fun σ hσ => ?_) hc
  show pushChain β n (liftChain hβ n σ.toChain) = σ.toChain
  rw [liftChain, evalChain_toChain, dif_pos hσ, pushChain_toChain,
    (exists_comp_eq hβ hσ).choose_spec]

/-! ### The form -/

theorem range_restrictVertices_subset {m : ℕ} (σ : SingularSimplex X n)
    (f : Fin (m + 1) → Fin (n + 1)) : range (σ.restrictVertices f) ⊆ range σ :=
  range_comp_subset_range _ σ

section Boxes

variable {k : ℕ} {β : Fin k → C(Fin 4 → ℝ, X)} {U V : Set X} {c : singularChains X 4}

/-- At a box the product of the cocycles of the two planes is one on every fine subdivision of a
chain of degree one at the centre with boundary off `U`. -/
theorem eventually_cupEvaluation_box (i : Fin k) (hβ : IsOpenEmbedding (β i))
    (hV : IsOpen V) (hUV : U ∪ V = univ)
    (hcocore : U ∩ closure (β i '' {w | offCocorePair w = 0}) ⊆ β i '' {w | offCocorePair w = 0})
    (hcore : Disjoint (closure (β i '' {w | offCorePair w = 0})) V)
    (hdeg : IsNullAway {β i (cubeCenter 4)} (c - pushChain (β i) 4 (cubeChain 4))) :
    ∀ᶠ r in atTop, cupEvaluation ((subdivideChain X 4)^[r] c)
      (boxPullback (β i) (planeCocycle offCorePair)) (boxPullback (β i) (planeCocycle
          offCocorePair)) = 1 := by
  classical
  set K := cupTwoTwo (boxPullback (β i) (planeCocycle offCorePair)) (boxPullback (β i)
      (planeCocycle offCocorePair))
  obtain ⟨b, hb⟩ := hdeg
  set p := β i (cubeCenter 4) with hp
  -- away from the centre the product vanishes near each point
  have hzero : ∀ q : X, q ≠ p → ∃ O, IsOpen O ∧ q ∈ O ∧
      ∀ σ : SingularSimplex X 4, range σ ⊆ O → K σ = 0 := by
    intro q hq
    have hof : ∀ (O : Set X), IsOpen O → q ∈ O →
        (Disjoint O (β i '' {w | offCorePair w = 0}) ∨ Disjoint O (β i '' {w | offCocorePair w =
            0})) →
        ∃ O, IsOpen O ∧ q ∈ O ∧ ∀ σ : SingularSimplex X 4, range σ ⊆ O → K σ = 0 :=
      fun O hO hqO h => ⟨O, hO, hqO, fun σ hσ => h.elim
        (fun h => mul_eq_zero_of_left (boxPullback_planeCocycle_eq_zero
          (h.mono_left ((range_restrictVertices_subset σ _).trans hσ))) _)
        fun h => mul_eq_zero_of_right _ (boxPullback_planeCocycle_eq_zero
          (h.mono_left ((range_restrictVertices_subset σ _).trans hσ)))⟩
    by_cases hr : q ∈ range (β i)
    · obtain ⟨w, rfl⟩ := hr
      by_cases hw : offCorePair w = 0
      · have hw' : offCocorePair w ≠ 0 := fun h0 => hq (congrArg (β i) (funext fun j => by
          have h1 := congrArg Complex.re hw
          have h2 := congrArg Complex.im hw
          have h3 := congrArg Complex.re h0
          have h4 := congrArg Complex.im h0
          simp [centredPair] at h1 h2 h3 h4
          fin_cases j <;> simp [cubeCenter] <;> linarith))
        exact hof (β i '' {v | offCocorePair v ≠ 0}) (hβ.isOpenMap _ (isOpen_ne_fun
            offCocorePair.continuous
          continuous_const)) ⟨w, hw', rfl⟩ (Or.inr ((disjoint_image_iff hβ.injective).2
            (disjoint_left.2 fun _ h h' => h h')))
      · exact hof (β i '' {v | offCorePair v ≠ 0}) (hβ.isOpenMap _ (isOpen_ne_fun
            offCorePair.continuous
          continuous_const)) ⟨w, hw, rfl⟩ (Or.inl ((disjoint_image_iff hβ.injective).2
            (disjoint_left.2 fun _ h h' => h h')))
    · by_cases hqU : q ∈ U
      · exact hof (closure (β i '' {w | offCocorePair w = 0}))ᶜ isClosed_closure.isOpen_compl
          (fun h => hr (image_subset_range _ _ (hcocore ⟨hqU, h⟩)))
          (Or.inr (disjoint_compl_left.mono_right subset_closure))
      · have hqV : q ∈ V := (hUV.ge (mem_univ q)).resolve_left hqU
        exact hof V hV hqV (Or.inl (hcore.symm.mono_right subset_closure))
  choose O hO hqO hKO using hzero
  -- the product is a cocycle on small simplices
  let O₁ : X → Set X := fun q => if hq : q = p then range (β i) else O q hq
  have hO₁ : ∀ q, IsOpen (O₁ q) := fun q => by
    simp only [O₁]; split_ifs with h; exacts [hβ.isOpen_range, hO q h]
  have hcover : ∀ q, ∃ q', q ∈ O₁ q' := fun q => ⟨q, by
    simp only [O₁]; split_ifs with h; exacts [h ▸ ⟨_, rfl⟩, hqO q h]⟩
  let W : ({q // q ≠ p} : Type) → Set ({q | q ≠ p} : Set X) := fun q =>
    Subtype.val ⁻¹' O q.1 q.2
  obtain ⟨r', hr'⟩ := exists_pushChain_eq hb
  filter_upwards [eventually_iterate_subdivideChain_mem hO₁ hcover b,
    eventually_iterate_subdivideChain_mem (U := W)
      (fun q => (hO q.1 q.2).preimage continuous_subtype_val)
      (fun q => ⟨⟨q.1, q.2⟩, hqO q.1 q.2⟩) r'] with r hbr hrr
  have hB : evalChain K (singularBoundary X 4 ((subdivideChain X 5)^[r] b)) = 0 := by
    refine DFunLike.congr_fun (?_ : (evalChain K).comp (singularBoundary X 4) = _) _ |>.trans
      (evalChain_eq_zero_of_mem (a := fun σ => evalChain K (singularBoundary X 4 σ.toChain))
        (fun σ ⟨q, hσ⟩ => ?_) hbr)
    · exact singularChains_addHom_ext fun σ => by simp
    · simp only [O₁] at hσ
      split_ifs at hσ with hq
      · obtain ⟨τ, rfl⟩ := exists_comp_eq hβ.isEmbedding hσ
        rw [← pushChain_toChain, ← pushChain_singularBoundary]
        show cupEvaluation (pushChain (β i) 4 _) _ _ = 0
        rw [cupEvaluation_pushChain]
        change cupEvaluation _ (fun τ => boxPullback (β i) _ ((β i).comp τ))
          (fun τ => boxPullback (β i) _ ((β i).comp τ)) = 0
        simp only [boxPullback_comp hβ.injective]
        exact cupEvaluation_singularBoundary (A := ∅)
          (planeCocycle_mem_relativeTwoCocycles _ fun _ h => h.elim)
          (planeCocycle_mem_relativeTwoCocycles _ fun _ h => h.elim) _
      · rw [singularBoundary_toChain, map_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [map_zsmul, evalChain_toChain, hKO q hq _ ((range_comp_subset_range _ σ).trans hσ),
          smul_zero]
  have hR : evalChain K ((subdivideChain X 4)^[r]
      (c - pushChain (β i) 4 (cubeChain 4) - singularBoundary X 4 b)) = 0 := by
    rw [← hr', iterate_subdivideChain_pushChain]
    refine evalChain_eq_zero_of_mem (P := fun σ => ∃ q, ∃ h : q ≠ p, range σ ⊆ O q h)
      (fun σ ⟨q, h, hσ⟩ => hKO q h σ hσ) ?_
    refine map_mem_of_mem_chainsOf _ (fun σ ⟨q, hσ⟩ => ?_) hrr
    rw [pushChain_toChain]
    exact toChain_mem_chainsOf ⟨q.1, q.2, by rintro _ ⟨t, rfl⟩; exact hσ ⟨t, rfl⟩⟩
  have hQ : evalChain K ((subdivideChain X 4)^[r] (pushChain (β i) 4 (cubeChain 4))) = 1 := by
    show cupEvaluation _ _ _ = 1
    rw [iterate_subdivideChain_pushChain, cupEvaluation_pushChain]
    change cupEvaluation _ (fun τ => boxPullback (β i) _ ((β i).comp τ))
      (fun τ => boxPullback (β i) _ ((β i).comp τ)) = 1
    simp only [boxPullback_comp hβ.injective]
    exact cupEvaluation_planeCocycle r
  rw [iterate_map_sub, iterate_map_sub, map_sub, map_sub, hQ,
    ← singularBoundary_iterate_subdivideChain, hB] at hR
  show evalChain K _ = 1
  linarith

/-- The value of the product of a cocycle localised at the cores and one localised at the cocores
is the sum over the boxes of the products of the multipliers. -/
theorem cupEvaluation_eq_sum_of_boxes (hβ : ∀ i, IsOpenEmbedding (β i)) (hU : IsOpen U)
    (hV : IsOpen V) (hUV : U ∪ V = univ) {A : Set X} (hAV : A ⊆ V)
    (hcocore : ∀ i, U ∩ closure (β i '' {w | offCocorePair w = 0}) ⊆ β i '' {w | offCocorePair w =
        0})
    (hcore : ∀ i, Disjoint (closure (β i '' {w | offCorePair w = 0})) V)
    (hc : singularBoundary X 3 c ∈ chainsWithin A 3)
    (hdeg : ∀ i, IsNullAway {β i (cubeCenter 4)} (c - pushChain (β i) 4 (cubeChain 4)))
    {x y : SingularSimplex X 2 → ℝ} (hx : x ∈ relativeTwoCocycles A)
    (hy : y ∈ relativeTwoCocycles A) (hxV : ∀ σ : SingularSimplex X 2, range σ ⊆ V → x σ = 0) (cy
        dx : Fin k → ℝ)
    (g : SingularSimplex X 1 → ℝ)
    (hyU : ∀ q ∈ U, ∃ N ∈ 𝓝 q, ∀ σ : SingularSimplex X 2, range σ ⊆ N →
      y σ = ∑ i, cy i * boxPullback (β i) (planeCocycle offCocorePair) σ + coboundaryOne g σ)
    (hxbox : ∀ i, ∃ h : SingularSimplex (Fin 4 → ℝ) 1 → ℝ,
      (∀ e, range ((β i).comp e) ⊆ V → h e = 0) ∧
        ∀ τ, x ((β i).comp τ) = dx i * planeCocycle offCorePair τ + coboundaryOne h τ) :
    cupEvaluation c x y = ∑ i, dx i * cy i := by
  classical
  let φ : Fin k → SingularSimplex X 2 → ℝ := fun i => boxPullback (β i) (planeCocycle offCocorePair)
  -- a cover adapted to the boxes and to the expression of `y`
  have hO : ∀ q : X, ∃ O, IsOpen O ∧ q ∈ O ∧ (q ∈ V → O ⊆ V) ∧
      (q ∈ U → O ⊆ U ∧ (∀ σ : SingularSimplex X 2, range σ ⊆ O → y σ = ∑ i, cy i * φ i σ +
          coboundaryOne g σ) ∧
        ∀ i, O ⊆ range (β i) ∨ Disjoint O (β i '' {w | offCocorePair w = 0})) := by
    intro q
    have h1 : ∀ i, q ∈ U → ∃ O, IsOpen O ∧ q ∈ O ∧
        (O ⊆ range (β i) ∨ Disjoint O (β i '' {w | offCocorePair w = 0})) := fun i hq => by
      by_cases hr : q ∈ range (β i)
      · exact ⟨_, (hβ i).isOpen_range, hr, Or.inl subset_rfl⟩
      · exact ⟨_, isClosed_closure.isOpen_compl,
          fun h => hr (image_subset_range _ _ (hcocore i ⟨hq, h⟩)),
          Or.inr (disjoint_compl_left.mono_right subset_closure)⟩
    by_cases hq : q ∈ U
    · choose O hO hqO hOi using fun i => h1 i hq
      obtain ⟨N, hN, hNy⟩ := hyU q hq
      refine ⟨(interior N ∩ U ∩ if q ∈ V then V else univ) ∩ ⋂ i, O i, ?_,
        ⟨⟨⟨mem_interior_iff_mem_nhds.2 hN, hq⟩, by split_ifs with h; exacts [h, trivial]⟩,
          mem_iInter.2 hqO⟩, fun h z hz => ?_, fun _ => ⟨fun z hz => hz.1.1.2, fun σ hσ =>
          hNy σ fun z hz => interior_subset (hσ hz).1.1.1, fun i => ?_⟩⟩
      · refine ((isOpen_interior.inter hU).inter ?_).inter (isOpen_iInter_of_finite hO)
        split_ifs
        exacts [hV, isOpen_univ]
      · have := hz.1.2
        rwa [if_pos h] at this
      · exact (hOi i).imp (fun h z hz => h (mem_iInter.1 hz.2 i))
          fun h => h.mono_left fun z hz => mem_iInter.1 hz.2 i
    · exact ⟨V, hV, (hUV.ge (mem_univ q)).resolve_left hq, fun _ => subset_rfl,
        fun h => absurd h hq⟩
  choose O hOopen hqO hOV hOU using hO
  have hev : ∀ i, ∀ᶠ r in atTop, cupEvaluation ((subdivideChain X 4)^[r] c)
      (boxPullback (β i) (planeCocycle offCorePair)) (φ i) = 1 := fun i =>
    eventually_cupEvaluation_box i (hβ i) hV hUV (hcocore i) (hcore i) (hdeg i)
  obtain ⟨r, hsmall, hbox⟩ := ((eventually_iterate_subdivideChain_mem hOopen
    (fun q => ⟨q, hqO q⟩) c).and (eventually_all.2 hev)).exists
  rw [← cupEvaluation_iterate_subdivideChain hx hy hc r]
  set c' := (subdivideChain X 4)^[r] c with hc'
  have hdc' : singularBoundary X 3 c' ∈ chainsWithin V 3 := by
    rw [hc', singularBoundary_iterate_subdivideChain]
    exact chainsWithin_mono hAV (iterate_subdivideChain_mem_chainsWithin hc r)
  -- the part in `V` and the part in small sets of `U`
  obtain ⟨cV, hcV, cU, hcU, hsum⟩ := AddSubgroup.mem_sup.1 (chainsOf_le
    (H := chainsWithin V 4 ⊔ chainsOf fun σ => ∃ q, q ∈ U ∧ range σ ⊆ O q) (fun σ ⟨q, hσ⟩ => by
      by_cases hq : q ∈ V
      · exact AddSubgroup.mem_sup_left (toChain_mem_chainsOf (hσ.trans (hOV q hq)))
      · exact AddSubgroup.mem_sup_right
          (toChain_mem_chainsOf ⟨q, (hUV.ge (mem_univ q)).resolve_right hq, hσ⟩)) hsmall)
  have hdU : singularBoundary X 3 cU ∈ chainsWithin V 3 := by
    rw [← add_sub_cancel_left cV cU, hsum, map_sub]
    exact sub_mem hdc' (singularBoundary_mem_chainsWithin hcV)
  have hxV4 : ∀ b : SingularSimplex X 2 → ℝ, cupEvaluation cV x b = 0 := fun b =>
    evalChain_eq_zero_of_mem (fun σ hσ => mul_eq_zero_of_left
      (hxV _ ((range_restrictVertices_subset σ _).trans hσ)) _) hcV
  have hyexp : cupEvaluation cU x y =
      ∑ i, cy i * cupEvaluation cU x (φ i) + cupEvaluation cU x (coboundaryOne g) := by
    have : cupEvaluation cU x (y - (∑ i, cy i • φ i + coboundaryOne g)) = 0 :=
      evalChain_eq_zero_of_mem (fun σ ⟨q, hq, hσ⟩ => mul_eq_zero_of_right _ (by
        rw [Pi.sub_apply, (hOU q hq).2.1 _ ((range_restrictVertices_subset σ _).trans hσ)]
        simp [Finset.sum_apply])) hcU
    rw [map_sub, sub_eq_zero] at this
    rw [this, map_add, map_sum]
    simp only [map_smul, smul_eq_mul]
  have hg0 : cupEvaluation cU x (coboundaryOne g) = 0 := by
    rw [cupEvaluation_coboundary_right hx]
    exact evalChain_eq_zero_of_mem (fun τ hτ => mul_eq_zero_of_left
      (hxV _ ((range_restrictVertices_subset τ _).trans hτ)) _) hdU
  rw [← hsum, cupEvaluation_add, hxV4, zero_add, hyexp, hg0, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm (dx i)]
  congr 1
  -- in one box
  have hinj := (hβ i).injective
  obtain ⟨cM, hcM, cN, hcN, hsum'⟩ := AddSubgroup.mem_sup.1 (chainsOf_le
    (H := chainsWithin (range (β i)) 4 ⊔ chainsWithin (β i '' {w | offCocorePair w = 0})ᶜ 4)
    (fun σ ⟨q, hq, hσ⟩ => ((hOU q hq).2.2 i).elim
      (fun h => AddSubgroup.mem_sup_left (toChain_mem_chainsOf (hσ.trans h)))
      fun h => AddSubgroup.mem_sup_right (toChain_mem_chainsOf
        (hσ.trans (subset_compl_iff_disjoint_right.2 h)))) hcU)
  have hN0 : ∀ a : SingularSimplex X 2 → ℝ, cupEvaluation cN a (φ i) = 0 := fun a =>
    evalChain_eq_zero_of_mem (fun σ hσ => mul_eq_zero_of_right _
      (boxPullback_planeCocycle_eq_zero (subset_compl_iff_disjoint_right.1
        ((range_restrictVertices_subset σ _).trans hσ)))) hcN
  have hM := pushChain_liftChain (hβ i).isEmbedding hcM
  set m := liftChain (hβ i).isEmbedding 4 cM
  obtain ⟨h, hhV, hxh⟩ := hxbox i
  have hdm : singularBoundary (Fin 4 → ℝ) 3 m ∈ chainsOf fun τ : SingularSimplex (Fin 4 → ℝ) 3 =>
      range ((β i).comp τ) ⊆ V ∨ ∀ t, offCocorePair (τ t) ≠ 0 := by
    rw [← liftChain_pushChain (hβ i).isEmbedding (singularBoundary _ 3 m),
      pushChain_singularBoundary, hM, ← add_sub_cancel_right cM cN, hsum', map_sub]
    have key : ∀ {P : Set X} {z : singularChains X 3}, z ∈ chainsWithin P 3 →
        (∀ τ : SingularSimplex (Fin 4 → ℝ) 3, range ((β i).comp τ) ⊆ P →
          range ((β i).comp τ) ⊆ V ∨ ∀ t, offCocorePair (τ t) ≠ 0) →
        liftChain (hβ i).isEmbedding 3 z ∈ chainsOf fun τ : SingularSimplex (Fin 4 → ℝ) 3 =>
          range ((β i).comp τ) ⊆ V ∨ ∀ t, offCocorePair (τ t) ≠ 0 := fun {P z} hz hP => by
      refine map_mem_of_mem_chainsOf _ (fun σ hσ => ?_) hz
      rw [liftChain, evalChain_toChain]
      split_ifs with hr
      · refine toChain_mem_chainsOf (hP _ ?_)
        rwa [(exists_comp_eq (hβ i).isEmbedding hr).choose_spec]
      · exact zero_mem _
    rw [map_sub]
    exact sub_mem (key hdU fun τ hτ => Or.inl hτ) (key (singularBoundary_mem_chainsWithin hcN)
      fun τ hτ => Or.inr fun t ht => hτ ⟨t, rfl⟩ ⟨τ t, ht, rfl⟩)
  have hξ : planeCocycle offCocorePair ∈ relativeTwoCocycles (∅ : Set (Fin 4 → ℝ)) :=
    planeCocycle_mem_relativeTwoCocycles _ fun _ h => h.elim
  have hpull : ∀ a : SingularSimplex X 2 → ℝ, cupEvaluation cU a (φ i) =
      cupEvaluation m (fun τ => a ((β i).comp τ)) (planeCocycle offCocorePair) := fun a => by
    rw [← hsum', cupEvaluation_add, hN0, add_zero, ← hM, cupEvaluation_pushChain]
    exact congrArg _ (funext (boxPullback_comp hinj _))
  have hone : cupEvaluation m (planeCocycle offCorePair) (planeCocycle offCocorePair) = 1 := by
    have hV0 : cupEvaluation cV (boxPullback (β i) (planeCocycle offCorePair)) (φ i) = 0 :=
      evalChain_eq_zero_of_mem (fun σ hσ => mul_eq_zero_of_left (boxPullback_planeCocycle_eq_zero
        ((hcore i).mono_left subset_closure |>.symm.mono_left
          ((range_restrictVertices_subset σ _).trans hσ))) _) hcV
    rw [← hbox i, ← hsum, cupEvaluation_add, hV0, zero_add, hpull]
    exact congrArg (fun a => cupEvaluation m a _) (funext (boxPullback_comp hinj _)).symm
  have hexp : (fun τ => x ((β i).comp τ)) = dx i • planeCocycle offCorePair + coboundaryOne h :=
    funext hxh
  rw [hpull, hexp, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    hone, mul_one, cupEvaluation_coboundary_left h hξ,
    evalChain_eq_zero_of_mem (fun τ hτ => ?_) hdm, add_zero]
  exact hτ.elim (fun hτ => mul_eq_zero_of_left
      (hhV (τ.restrictVertices _) ((range_restrictVertices_subset ((β i).comp τ) _).trans hτ)) _)
    fun hτ => mul_eq_zero_of_right _ (planeCocycle_eq_zero fun t => hτ _)

end Boxes

end Canon

end
