/-
What a straight embedding of half-open cylinders leaves over a surface with holes.
-/
import Canon.Lemmas.Topology.EndProduct.Straight

/-!
# What an embedding of half-open cylinders leaves over a surface with holes

An embedding of half-open cylinders on surfaces is straight near some lines.  Holes around these
lines are cut out of both surfaces.  What the embedding leaves over the surface with holes is a
manifold, and both its ends carry its homotopy type, as they do before the holes are cut.

## Main definitions

* `EndProduct.holedRest j φ`: what the embedding `j` leaves over the surface with the holes `φ`.

## Main results

* `EndProduct.isTopologicalManifold_holedRest`: the manifold and its boundary.
* `EndProduct.exists_homotopyEquiv_holedRest`: the ends are homotopy equivalent to it.
* `EndProduct.isPreconnected_range_holed`: the part below it is connected.
-/

open Set Function Topology TopManifold Metric
open scoped unitInterval

namespace EndProduct

/-- A compact interval is a manifold bounded by its ends. -/
theorem isTopologicalManifold_Icc {a b : ℝ} (h : a < b) : IsTopologicalManifold 1 (Icc a b) ∧
    ∀ t : Icc a b, t ∈ TopManifold.boundary 1 (Icc a b) ↔ (t : ℝ) = a ∨ (t : ℝ) = b := by
  have hch : ∀ x : ℝ, ∃ Ψ : OpenPartialHomeomorph ℝ (EuclideanSpace ℝ (Fin (0 + 1))),
      x ∈ Ψ.source := fun x => ⟨euclideanLine.symm.toOpenPartialHomeomorph, trivial⟩
  refine ⟨isTopologicalManifold_of_flatSide hch (isFlatSideAt_Icc h), fun t => ?_⟩
  refine (Set.ext_iff.1 (boundary_of_flatSide hch (isFlatSideAt_Icc h)) t).trans ?_
  rw [mem_preimage, frontier_Icc h.le]
  rfl

variable {ι X Y : Type*} [TopologicalSpace ι] [TopologicalSpace X] [TopologicalSpace Y]
  {j : Y × Ioc (0 : ℝ) 1 → X × Ioc (0 : ℝ) 1} {φ : ι × EuclideanSpace ℝ (Fin 2) → X}
  {ψ : ι × EuclideanSpace ℝ (Fin 2) → Y} {r : Ioo (0 : ℝ) 1}

/-- What the embedding `j` leaves over the space with the holes `φ`. -/
def holedRest (j : Y × Ioc (0 : ℝ) 1 → X × Ioc (0 : ℝ) 1) (φ : ι × EuclideanSpace ℝ (Fin 2) → X) :
    Set (holed φ × Ioc (0 : ℝ) 1) :=
  {p | (p.1.1, p.2) ∈ rest j}

variable [Finite ι] [DiscreteTopology ι]

/-- **What is left over a surface with holes is a manifold**, and its boundary is made of the top,
of the image of the top and of the side over the boundary. -/
theorem isTopologicalManifold_holedRest {k : Y × Ioo (0 : ℝ) 2 → X × Ioc (0 : ℝ) 1}
    (hX : IsTopologicalManifold 2 X) (hY : IsTopologicalManifold 2 Y) (hk : IsOpenEmbedding k)
    (hj : IsEndEmbedding (k ∘ inclusion)) (h : IsStraightNear (k ∘ inclusion) φ ψ r) :
    IsTopologicalManifold 3 (holedRest (k ∘ inclusion) φ) ∧ ∀ p : holedRest (k ∘ inclusion) φ,
      p ∈ TopManifold.boundary 3 (holedRest (k ∘ inclusion) φ) ↔
        p.1.1 ∈ TopManifold.boundary 2 (holed φ) ∨ (p.1.2 : ℝ) = 1 ∨
          (p.1.1.1, p.1.2) ∈ range (k ∘ inclusion) := by
  have hφ := h.isOpenEmbedding
  obtain ⟨hP, hPb⟩ := isTopologicalManifold_holed hX hφ
  obtain ⟨hR, hRb⟩ := isTopologicalManifold_rest hX hY hk hj
  obtain ⟨hI, hIb⟩ := isTopologicalManifold_Icc r.2.2
  have := hX.t2Space
  have := hX.secondCountableTopology
  -- the part over the discs
  let W : Set (holed φ) := Subtype.val ⁻¹' range φ
  have hW : IsOpen W := hφ.isOpen_range.preimage continuous_subtype_val
  have hf : ∃ f : W × Icc (r : ℝ) 1 → holedRest (k ∘ inclusion) φ, IsOpenEmbedding f ∧
      (∀ q, (f q).1 = (q.1.1, ⟨q.2, r.2.1.trans_le q.2.2.1, q.2.2.2⟩)) ∧
        ∀ p : holedRest (k ∘ inclusion) φ, p.1.1.1 ∈ range φ → p ∈ range f := by
    have hm : ∀ q : W × Icc (r : ℝ) 1, (q.1.1, (⟨q.2, r.2.1.trans_le q.2.2.1, q.2.2.2⟩ :
        Ioc (0 : ℝ) 1)) ∈ holedRest (k ∘ inclusion) φ := by
      rintro ⟨⟨x, p, hp⟩, t⟩ h'
      refine t.2.1.not_gt ((h.mem_image_iff p ⟨t, r.2.1.trans_le t.2.1, t.2.2⟩).1 ?_)
      rw [hp]
      exact h'
    have he' : IsEmbedding fun t : Icc (r : ℝ) 1 =>
        (⟨t, r.2.1.trans_le t.2.1, t.2.2⟩ : Ioc (0 : ℝ) 1) :=
      .of_comp (by fun_prop) continuous_subtype_val .subtypeVal
    have hr : ∀ p : holedRest (k ∘ inclusion) φ, p.1.1.1 ∈ range φ →
        p ∈ range fun q => (⟨_, hm q⟩ : holedRest (k ∘ inclusion) φ) := by
      rintro ⟨⟨x, t⟩, ht⟩ ⟨p, hp⟩
      refine ⟨(⟨x, p, hp⟩, ⟨t, not_lt.1 fun h' => ht ?_, t.2.2⟩), rfl⟩
      rw [← hp]
      exact (h.mem_image_iff p _).2 h'
    refine ⟨fun q => ⟨_, hm q⟩, ⟨.of_comp (by fun_prop) continuous_subtype_val
      (IsEmbedding.subtypeVal.prodMap he'), ?_⟩, fun _ => rfl, hr⟩
    convert hφ.isOpen_range.preimage (f := fun p : holedRest (k ∘ inclusion) φ => p.1.1.1)
      (by fun_prop) using 1
    refine Subset.antisymm ?_ hr
    rintro _ ⟨q, rfl⟩
    exact q.1.2
  -- the part off the discs
  let V : Set (rest (k ∘ inclusion)) := {p | p.1.1 ∉ φ '' {p | ‖p.2‖ ≤ 1}}
  have hV : IsOpen V := (isClosed_image_norm_le hφ.continuous).isOpen_compl.preimage
    (f := fun p : rest (k ∘ inclusion) => p.1.1) (by fun_prop)
  have hg : ∃ g : V → holedRest (k ∘ inclusion) φ, IsOpenEmbedding g ∧
      (∀ p, ((g p).1.1.1, (g p).1.2) = p.1.1) ∧
        ∀ p : holedRest (k ∘ inclusion) φ, p.1.1.1 ∉ range φ → p ∈ range g := by
    have hm : ∀ p : V, p.1.1.1 ∈ holed φ := fun p ⟨q, hq, e⟩ =>
      p.2 ⟨q, (show ‖q.2‖ < 1 from hq).le, e⟩
    have hr : ∀ p : holedRest (k ∘ inclusion) φ, p.1.1.1 ∉ φ '' {p | ‖p.2‖ ≤ 1} →
        p ∈ range fun p : V =>
          (⟨(⟨p.1.1.1, hm p⟩, p.1.1.2), p.1.2⟩ : holedRest (k ∘ inclusion) φ) :=
      fun p hp => ⟨⟨⟨_, p.2⟩, hp⟩, rfl⟩
    refine ⟨fun p => ⟨(⟨p.1.1.1, hm p⟩, p.1.1.2), p.1.2⟩, ⟨.of_comp (by fun_prop)
      (g := fun p : holedRest (k ∘ inclusion) φ => (p.1.1.1, p.1.2)) (by fun_prop)
      (IsEmbedding.subtypeVal.comp .subtypeVal), ?_⟩, fun _ => rfl,
      fun p hp => hr p fun ⟨q, _, e⟩ => hp ⟨q, e⟩⟩
    convert (isClosed_image_norm_le hφ.continuous).isOpen_compl.preimage
      (f := fun p : holedRest (k ∘ inclusion) φ => p.1.1.1) (by fun_prop) using 1
    refine Subset.antisymm ?_ hr
    rintro _ ⟨p, rfl⟩
    exact p.2
  obtain ⟨f, hf, hf', hfr⟩ := hf
  obtain ⟨g, hg, hg', hgr⟩ := hg
  refine ⟨isTopologicalManifold_of_forall_exists_chart fun p => ?_, fun p => ?_⟩
  · by_cases hp : p.1.1.1 ∈ range φ
    · obtain ⟨q, rfl⟩ := hfr p hp
      exact ((hP.of_isOpen hW).prod_one hI).exists_halfSpace_chart_apply hf q
    · obtain ⟨q, rfl⟩ := hgr p hp
      exact (hR.of_isOpen hV).exists_halfSpace_chart_apply hg q
  · by_cases hp : p.1.1.1 ∈ range φ
    · obtain ⟨q, rfl⟩ := hfr p hp
      have h1 := (mem_boundary_iff_of_isOpenEmbedding (n := 3) hf q).trans
        (mem_boundary_prod_iff_of_halfSpace_charts ((hP.of_isOpen hW).exists_halfSpace_chart q.1)
          (hI.exists_halfSpace_chart q.2))
      rw [h1, hIb, ← mem_boundary_iff_of_isOpenEmbedding hW.isOpenEmbedding_subtypeVal, hf',
        hj.mem_range_iff_le hφ.isOpen_range (forall_mem_range.2 h.mem_image_iff) q.1.2]
      refine or_congr .rfl (or_comm.trans (or_congr .rfl ⟨fun e => e.le, fun e => ?_⟩))
      exact le_antisymm e q.2.2.1
    · obtain ⟨q, rfl⟩ := hgr p hp
      have h1 := (mem_boundary_iff_of_isOpenEmbedding (n := 3) hg q).trans
        (mem_boundary_iff_of_isOpenEmbedding (n := 3) hV.isOpenEmbedding_subtypeVal q).symm
      have e1 : (g q).1.1.1 = q.1.1.1 := congrArg Prod.fst (hg' q)
      have e2 : (g q).1.2 = q.1.1.2 := congrArg Prod.snd (hg' q)
      rw [h1, hRb, hPb, hg', e1, e2]
      exact or_congr
        (or_iff_left fun ⟨p, hp, e⟩ => q.2 ⟨p, (show ‖p.2‖ = 1 from hp).le, e⟩).symm .rfl

omit [Finite ι] [DiscreteTopology ι] in
/-- What is left over a surface with holes is compact. -/
theorem compactSpace_holedRest [CompactSpace X] [CompactSpace Y] (hj : IsEndEmbedding j)
    (hφ : IsOpenEmbedding φ) : CompactSpace (holedRest j φ) := by
  have hw : IsClosedEmbedding fun p : holedRest j φ => (p.1.1.1, p.1.2) := by
    refine ⟨(IsEmbedding.subtypeVal.prodMap .id).comp .subtypeVal, ?_⟩
    convert ((isClosed_holed hφ).preimage (f := fun p : X × Ioc (0 : ℝ) 1 => p.1)
      continuous_fst).inter hj.isOpen_image.isClosed_compl using 1
    ext p
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨q.1.1.2, q.2⟩
    · exact fun hp => ⟨⟨(⟨p.1, hp.1⟩, p.2), hp.2⟩, rfl⟩
  refine isCompact_univ_iff.1 ?_
  convert hw.isCompact_preimage hj.isCompact_compl using 1
  exact (eq_univ_of_forall fun p => p.2).symm

open unitInterval in
omit [TopologicalSpace ι] [Finite ι] [DiscreteTopology ι] in
/-- A homeomorphism of the product with what is left over a surface with holes that keeps the top is
a product structure there. -/
theorem isProductAbove_of_homeomorph_holedRest (hj : IsEndEmbedding j)
    (H : holed φ × I ≃ₜ holedRest j φ)
    (h0 : ∀ x, (H (x, 0)).1 = (x, ⟨1, one_pos, le_rfl⟩))
    (h1 : ∀ p : holedRest j φ, p ∈ range (fun x => H (x, 1)) ↔ (p.1.1.1, p.1.2) ∈ range j)
    {Φ : X × I → X × Ioc (0 : ℝ) 1}
    (hΦ : ∀ (x : holed φ) t, Φ (x, t) = ((H (x, σ t)).1.1.1, (H (x, σ t)).1.2)) :
    IsProductAbove j (holed φ) Φ := by
  have hinj : Injective fun p : holed φ × Ioc (0 : ℝ) 1 => (p.1.1, p.2) := fun p q h =>
    Prod.ext (Subtype.ext (congrArg Prod.fst h :)) (congrArg Prod.snd h :)
  refine ⟨?_, ?_, ?_, fun x hx => ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (holed φ ×ˢ univ).domRestrict Φ = fun q => ((H (⟨q.1.1, q.2.1⟩, σ q.1.2)).1.1.1,
        (H (⟨q.1.1, q.2.1⟩, σ q.1.2)).1.2) := funext fun q => hΦ ⟨q.1.1, q.2.1⟩ q.1.2
    rw [this]
    fun_prop
  · rintro ⟨x, s⟩ ⟨hx, -⟩ ⟨y, t⟩ ⟨hy, -⟩ e
    have h2 := Prod.ext_iff.1 (H.injective (Subtype.ext (hinj
      ((hΦ ⟨x, hx⟩ s).symm.trans (e.trans (hΦ ⟨y, hy⟩ t))))))
    exact Prod.ext (congrArg Subtype.val h2.1 :) (symm_inj.1 h2.2)
  · ext p
    constructor
    · rintro ⟨⟨x, t⟩, ⟨hx, -⟩, rfl⟩
      rw [hΦ ⟨x, hx⟩]
      exact ⟨⟨(H _).1.1.2, trivial⟩, (H _).2⟩
    · intro hp
      obtain ⟨⟨x, t⟩, hq⟩ := H.surjective ⟨(⟨p.1, hp.1.1⟩, p.2), hp.2⟩
      refine ⟨(x, σ t), ⟨x.2, trivial⟩, ?_⟩
      rw [hΦ, symm_symm, hq]
  · rw [hΦ ⟨x, hx⟩, symm_one, h0]
  · ext p
    constructor
    · rintro ⟨⟨x, t⟩, ⟨hx, rfl⟩, rfl⟩
      rw [hΦ ⟨x, hx⟩, symm_zero]
      obtain ⟨y, hy⟩ := exists_apply_one_eq (H (⟨x, hx⟩, 1)).2 ((h1 _).1
        (mem_range_self (f := fun x => H (x, 1)) (⟨x, hx⟩ : holed φ)))
      exact ⟨⟨(H _).1.1.2, trivial⟩, _, rfl, hy⟩
    · rintro ⟨⟨hp, -⟩, ⟨y, t⟩, ht, e⟩
      obtain rfl : t = ⟨1, one_pos, le_rfl⟩ := Subtype.ext ht
      have hpr : (p.1, p.2) ∈ rest j := by
        rw [Prod.mk.eta, ← e]
        exact hj.apply_one_mem y
      obtain ⟨x, hx⟩ := (h1 ⟨(⟨p.1, hp⟩, p.2), hpr⟩).2 ⟨_, e⟩
      refine ⟨(x, 0), ⟨x.2, rfl⟩, ?_⟩
      rw [hΦ, symm_zero, show H (x, 1) = _ from hx]

section Equivalence

omit [TopologicalSpace ι] [TopologicalSpace X] [Finite ι] [DiscreteTopology ι] in
/-- The retraction along the radii does not change the heights over the discs. -/
theorem mem_iff_of_retraction {ρ : X → X} (hρ : ∀ x ∈ holed φ, ρ x = x)
    (hρ' : ∀ i v, v ≠ 0 → ‖v‖ ≤ 1 → ρ (φ (i, v)) = φ (i, ‖v‖⁻¹ • v)) {S : Set (X × Ioc (0 : ℝ) 1)}
    {T : Set (Ioc (0 : ℝ) 1)} (hS : ∀ p t, (φ p, t) ∈ S ↔ t ∈ T) {x : X}
    (hx : x ∉ φ '' {p | p.2 = 0}) (t : Ioc (0 : ℝ) 1) : (ρ x, t) ∈ S ↔ (x, t) ∈ S := by
  by_cases h : x ∈ holed φ
  · rw [hρ x h]
  · obtain ⟨⟨i, v⟩, hv, rfl⟩ := not_not.1 h
    rw [hρ' i v (fun h => hx ⟨_, h, rfl⟩) (show ‖v‖ < 1 from hv).le, hS, hS]

omit [DiscreteTopology ι] in
/-- **The top and the image of the top carry the homotopy type** of what is left over a surface with
holes. -/
theorem exists_homotopyEquiv_holedRest [CompactSpace X] [T2Space X] [T2Space Y]
    (hj : IsEndEmbedding j) (h : IsStraightNear j φ ψ r) :
    (∃ e : ContinuousMap.HomotopyEquiv (holed φ) (holedRest j φ),
      ∀ x, (e x).1 = (x, ⟨1, one_pos, le_rfl⟩)) ∧
      ∃ e : ContinuousMap.HomotopyEquiv (holed ψ) (holedRest j φ),
        ∀ y, ((e y).1.1.1, (e y).1.2) = j (y, ⟨1, one_pos, le_rfl⟩) := by
  let u : Ioc (0 : ℝ) 1 := ⟨1, one_pos, le_rfl⟩
  have hjc := hj.isClosedEmbedding.continuous
  let A := (φ '' {p | p.2 = 0})ᶜ
  let C := (ψ '' {p | p.2 = 0})ᶜ
  have hAC : ∀ q, (j q).1 ∈ A ↔ q.1 ∈ C := fun q => (h.mem_centre_iff q).not
  have hj' := hj.restrict hAC
  obtain ⟨e₀, he₀, -⟩ := hj'.exists_homotopyEquiv_top
  obtain ⟨e₁, he₁⟩ := hj'.exists_homotopyEquiv_bottom fun ε hε =>
    (hj.exists_forall_apply_lt hε).imp fun δ hδ q hq => hδ _ hq
  obtain ⟨ρ, hρc, hρm, hρ, hρ'⟩ := exists_retraction_holed h.isOpenEmbedding
  obtain ⟨τ, hτc, hτm, hτ, hτ'⟩ := exists_retraction_holed h.isOpenEmbedding_below
  rw [continuousOn_iff_continuous_domRestrict] at hρc hτc
  let j' : C × Ioc (0 : ℝ) 1 → A × Ioc (0 : ℝ) 1 := fun q =>
    (⟨(j (q.1, q.2)).1, (hAC (q.1, q.2)).2 q.1.2⟩, (j (q.1, q.2)).2)
  have hR : ∀ p : A × Ioc (0 : ℝ) 1, p ∈ rest j' ↔ (p.1.1, p.2) ∈ rest j := fun p => by
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(q.1, q.2), hq, rfl⟩
    · rintro ⟨q, hq, e⟩
      exact ⟨(⟨q.1, (hAC q).1 (by rw [e]; exact p.1.2)⟩, q.2), hq,
        Prod.ext (Subtype.ext (congrArg Prod.fst e :)) (congrArg Prod.snd e :)⟩
  have hA : ∀ x ∈ holed φ, x ∈ A := fun x hx ⟨p, hp, e⟩ => hx ⟨p, by
    simp [show p.2 = 0 from hp], e⟩
  have hC : ∀ y ∈ holed ψ, y ∈ C := fun y hy ⟨p, hp, e⟩ => hy ⟨p, by
    simp [show p.2 = 0 from hp], e⟩
  have hρR : ∀ (x : A) t, (ρ x, t) ∈ rest j ↔ (x.1, t) ∈ rest j := fun x t =>
    (mem_iff_of_retraction hρ hρ' (T := {t | (t : ℝ) < r}) h.mem_image_iff x.2 t).not
  have hyA : ∀ y : holed ψ, (j (y, u)).1 ∈ holed φ := fun y h' => y.2
    ((hj.fst_apply_one_mem_iff h.isOpenEmbedding h.mem_image_iff h.apply_one _ _).1 h')
  -- the retraction of what is left without the lines over the centres
  let b : C(holedRest j φ, rest j') := ⟨fun z => ⟨(⟨z.1.1.1, hA _ z.1.1.2⟩, z.1.2), (hR _).2 z.2⟩,
    by fun_prop⟩
  let b' : C(rest j', holedRest j φ) := ⟨fun p => ⟨(⟨ρ p.1.1, hρm p.1.1.2⟩, p.1.2),
    (hρR _ _).2 ((hR _).1 p.2)⟩, by
      have : Continuous fun p : rest j' => ρ p.1.1 :=
        hρc.comp (continuous_fst.comp continuous_subtype_val)
      exact ((this.subtype_mk _).prodMk (by fun_prop)).subtype_mk _⟩
  have hb : b'.comp b = .id _ := ContinuousMap.ext fun z =>
    Subtype.ext (Prod.ext (Subtype.ext (hρ _ z.1.1.2)) rfl)
  constructor
  · let a : C(holed φ, A) := ⟨fun x => ⟨x, hA _ x.2⟩, by fun_prop⟩
    let a' : C(A, holed φ) := ⟨fun x => ⟨ρ x, hρm x.2⟩, hρc.subtype_mk _⟩
    let i : C(holed φ, holedRest j φ) := ⟨fun x => ⟨(x, u), hj.one_mem x⟩, by fun_prop⟩
    have h1 : e₀.toFun.comp a = b.comp i := ContinuousMap.ext fun x => he₀ _
    have h2 : i.comp a' = b'.comp e₀.toFun := ContinuousMap.ext fun x =>
      (congrArg b' (he₀ x)).symm
    have h3 : a'.comp a = .id _ := ContinuousMap.ext fun x => Subtype.ext (hρ _ x.2)
    obtain ⟨e, he⟩ := e₀.exists_of_retract i h1 h2 h3 hb
    exact ⟨e, fun x => congrArg Subtype.val (DFunLike.congr_fun he x)⟩
  · let a : C(holed ψ, C) := ⟨fun y => ⟨y, hC _ y.2⟩, by fun_prop⟩
    let a' : C(C, holed ψ) := ⟨fun y => ⟨τ y, hτm y.2⟩, hτc.subtype_mk _⟩
    let i : C(holed ψ, holedRest j φ) := ⟨fun y => ⟨(⟨(j (y, u)).1, hyA y⟩, (j (y, u)).2),
      hj.apply_one_mem y⟩, by fun_prop⟩
    have h1 : e₁.toFun.comp a = b.comp i := ContinuousMap.ext fun y => he₁ _
    have hc : ∀ y : C, j (τ y, u) = (ρ (j (y, u)).1, (j (y, u)).2) := fun y => by
      by_cases hy : y.1 ∈ holed ψ
      · rw [hτ _ hy, hρ _ (hyA ⟨y, hy⟩)]
      · obtain ⟨⟨i, v⟩, hv, hp⟩ := not_not.1 hy
        have hv0 : v ≠ 0 := fun h => y.2 ⟨_, h, hp⟩
        have hv1 : ‖v‖ ≤ 1 := (show ‖v‖ < 1 from hv).le
        rw [← hp, hτ' i v hv0 hv1, h.apply_one, h.apply_one, hρ' i v hv0 hv1]
    have h2 : i.comp a' = b'.comp e₁.toFun := ContinuousMap.ext fun y => by
      refine Eq.trans ?_ (congrArg b' (he₁ y)).symm
      exact Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst (hc y) :))
        (congrArg Prod.snd (hc y) :))
    have h3 : a'.comp a = .id _ := ContinuousMap.ext fun y => Subtype.ext (hτ _ y.2)
    obtain ⟨e, he⟩ := e₁.exists_of_retract i h1 h2 h3 hb
    refine ⟨e, fun y => ?_⟩
    rw [show e y = i y from DFunLike.congr_fun he y]
    rfl

omit [DiscreteTopology ι] in
/-- The image of the smaller cylinder is connected over a surface with holes. -/
theorem isPreconnected_range_holed [T2Space X] (hj : IsEndEmbedding j)
    (h : IsStraightNear j φ ψ r) (hC : IsPreconnected (ψ '' {p | p.2 = 0})ᶜ) :
    IsPreconnected {p : holed φ × Ioc (0 : ℝ) 1 | (p.1.1, p.2) ∈ range j} := by
  have hjc := hj.isClosedEmbedding.continuous
  obtain ⟨ρ, hρc, hρm, hρ, hρ'⟩ := exists_retraction_holed h.isOpenEmbedding
  rw [continuousOn_iff_continuous_domRestrict] at hρc
  have hA : ∀ q : ↥(ψ '' {p | p.2 = 0})ᶜ × Ioc (0 : ℝ) 1,
      (j (q.1, q.2)).1 ∈ (φ '' {p | p.2 = 0})ᶜ := fun q => (h.mem_centre_iff _).not.2 q.1.2
  have hρR := fun (x : ↥(φ '' {p | p.2 = 0})ᶜ) => mem_iff_of_retraction hρ hρ'
    (T := {t : Ioc (0 : ℝ) 1 | (t : ℝ) ≤ r}) (h.mem_range_iff hj) x.2
  let g : ↥(ψ '' {p | p.2 = 0})ᶜ × Ioc (0 : ℝ) 1 → holed φ × Ioc (0 : ℝ) 1 := fun q =>
    (⟨ρ (j (q.1, q.2)).1, hρm (hA q)⟩, (j (q.1, q.2)).2)
  have hg : Continuous g := by
    have : Continuous fun q : ↥(ψ '' {p | p.2 = 0})ᶜ × Ioc (0 : ℝ) 1 => ρ (j (q.1, q.2)).1 :=
      hρc.comp (Continuous.subtype_mk (by fun_prop) hA)
    exact (this.subtype_mk _).prodMk (by fun_prop)
  have : PreconnectedSpace ↥(ψ '' {p | p.2 = 0})ᶜ := Subtype.preconnectedSpace hC
  have : PreconnectedSpace (Ioc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioc
  convert isPreconnected_range hg using 1
  ext p
  constructor
  · rintro ⟨q, hq⟩
    have hqC : q.1 ∈ (ψ '' {p | p.2 = 0})ᶜ := fun h' => by
      obtain ⟨p', hp', e⟩ := (h.mem_centre_iff q).2 h'
      exact p.1.2 ⟨p', by simp [show p'.2 = 0 from hp'], e.trans (congrArg Prod.fst hq)⟩
    refine ⟨(⟨q.1, hqC⟩, q.2), Prod.ext (Subtype.ext ?_) (congrArg Prod.snd hq :)⟩
    exact (congrArg ρ (congrArg Prod.fst hq :)).trans (hρ _ p.1.2)
  · rintro ⟨q, rfl⟩
    exact (hρR ⟨_, hA q⟩ _).2 ⟨_, rfl⟩

end Equivalence

end EndProduct
