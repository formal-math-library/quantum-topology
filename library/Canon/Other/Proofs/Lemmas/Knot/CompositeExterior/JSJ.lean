import Canon.Other.Proofs.Lemmas.Knot.CompositeExterior.Pieces
import Canon.Other.Proofs.Lemmas.Knot.TorusClass
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NotSeifertEnd
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.ProductPiece

/-!
# The geometric decomposition of a composite exterior

When the copied exteriors of a model are hyperbolic of finite volume and there are at least two,
their boundary tori form a minimal geometric decomposition of the complement of the core, whose
volume is then the sum of theirs.

## Main results

* `Canon.CompositeExterior.Model.hasJSJVolume`
-/

noncomputable section

open Function Set Topology Filter

namespace Canon

/-- A composite of maps injective on fundamental groups is injective on them. -/
theorem fundamentalGroup_map_injective_comp {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {g : C(Y, Z)} {f : C(X, Y)} {x : X}
    (hg : Injective (FundamentalGroup.map g (f x))) (hf : Injective (FundamentalGroup.map f x)) :
    Injective (FundamentalGroup.map (g.comp f) x) := fun a b h =>
  hf (hg ((fundamentalGroup_map_comp g f a).symm.trans (h.trans (fundamentalGroup_map_comp g f b))))

/-- A map with a left inverse is injective on fundamental groups. -/
theorem fundamentalGroup_map_injective_of_leftInverse {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : C(X, Y)} (g : C(Y, X)) (h : g.comp f = ContinuousMap.id X) (x : X) :
    Injective (FundamentalGroup.map f x) :=
  fundamentalGroup_map_injective_of_comp (g := g) (h ▸ fundamentalGroup_map_id_injective x)

/-- Homotopic maps are surjective on fundamental groups together. -/
theorem fundamentalGroup_map_surjective_of_homotopic {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f g : C(X, Y)} (h : f.Homotopic g) {x : X}
    (hg : Surjective (FundamentalGroup.map g x)) : Surjective (FundamentalGroup.map f x) := by
  obtain ⟨p, hp⟩ := exists_mulEquiv_of_homotopic h (x := x) rfl rfl
  intro a
  obtain ⟨b, hb⟩ := hg (FundamentalGroup.fundamentalGroupMulEquivOfPath p a)
  refine ⟨b, (FundamentalGroup.fundamentalGroupMulEquivOfPath p).injective ?_⟩
  rw [← hb]
  have hmap : ∀ k : C(X, Y), FundamentalGroup.mapOfEq k (rfl : k x = k x) b =
      FundamentalGroup.map k x b := fun k =>
    (FundamentalGroup.mapOfEq_apply _ _ _).trans (Path.Homotopic.Quotient.cast_rfl_rfl _)
  simpa only [hmap] using hp b

/-- An open subset of a manifold without boundary is one. -/
theorem manifoldInterior_eq_univ_of_isOpen {M : Type*} [TopologicalSpace M] {n : ℕ}
    (hM : manifoldInterior n M = univ) {S : Set M} (hS : IsOpen S) :
    manifoldInterior n S = univ := by
  refine eq_univ_of_forall fun x => ?_
  have : Nonempty S := ⟨x⟩
  obtain ⟨c, hc⟩ : (x : M) ∈ manifoldInterior n M := hM ▸ mem_univ _
  exact ⟨(hS.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val).trans c,
    by simp [hc]⟩

/-- The complement of the core of a tube in the three-sphere is orientable. -/
theorem IsTube.isOrientableManifold_compl_tubeCore {τ : SolidTorus → SphereThree} (hτ : IsTube τ) :
    IsOrientableManifold 3 ↥(tubeCore τ)ᶜ := by
  have h : IsClosed (tubeCore τ) := by
    rw [tubeCore, range_comp]
    exact ((isCompact_range (by unfold SolidTorus.core; fun_prop :
      Continuous SolidTorus.core)).image hτ.isEmbedding.continuous).isClosed
  let p : SphereThree := τ (SolidTorus.core 1)
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  let e := stereographic' 3 p
  have hsub : (tubeCore τ)ᶜ ⊆ e.source := fun x hx => by
    rw [stereographic'_source]
    exact fun hxp => hx ⟨1, (mem_singleton_iff.1 hxp).symm⟩
  exact isOrientableManifold_of_isOpenEmbedding (f := e.source.domRestrict e ∘ inclusion hsub)
    (e.isOpenEmbedding_restrict.comp
      (IsOpenEmbedding.inclusion hsub (h.isOpen_compl.preimage continuous_subtype_val)))

namespace CompositeExterior.Model

variable {τ : SolidTorus → SphereThree} {hτ : IsTube τ} {ι : Type}
  {σ : ι → SolidTorus → SphereThree} {hσ : ∀ i, IsTube (σ i)} (𝔐 : Model hτ σ hσ)

/-- The product with the copies indexed by `J` attached. -/
def union (J : Set ι) : Set ↥(range hτ.exteriorTorusMap)ᶜ :=
  range 𝔐.innerFibre ∪ ⋃ i ∈ J, (𝔐.torus i ∪ 𝔐.part i)

theorem isOpen_union [Finite ι] (J : Set ι) : IsOpen (𝔐.union J) := by
  have h : 𝔐.union J =
      range 𝔐.innerFibre ∪ ⋃ i ∈ J, (range 𝔐.innerFibre ∪ 𝔐.torus i ∪ 𝔐.part i) := by
    ext x; simp [union]; grind
  rw [h]
  exact 𝔐.isOpen_range_innerFibre.union
    (isOpen_biUnion fun i _ => 𝔐.isOpen_innerFibre_union_torus_union_part i)

theorem range_innerPiece_subset_union {J : Set ι} {i : ι} (hi : i ∈ J) :
    range (𝔐.innerPiece i) ⊆ 𝔐.union J := fun _ hx =>
  Or.inr (mem_iUnion₂.2 ⟨i, hi, 𝔐.torus_union_part i ▸ hx⟩)

theorem isConnected_union {J : Set ι} (hJ : J.Nonempty)
    (hP : ∀ i, IsConnected (𝔐.part i)) : IsConnected (𝔐.union J) := by
  obtain ⟨c, hc⟩ := 𝔐.isConnected_range_innerFibre.nonempty
  refine ⟨⟨c, Or.inl hc⟩, ?_⟩
  have h1 : ∀ i, IsPreconnected (range 𝔐.innerFibre ∪ (𝔐.torus i ∪ 𝔐.part i)) := fun i => by
    let x := (𝔐.innerPiece i).comp (hσ i).exteriorTorusMap (1, 1)
    have hx : x ∈ 𝔐.torus i := mem_range_self (f := (𝔐.innerPiece i).comp (hσ i).exteriorTorusMap) _
    have ha : IsPreconnected (range 𝔐.innerFibre ∪ 𝔐.torus i) :=
      𝔐.isConnected_range_innerFibre.isPreconnected.subset_closure subset_union_left
        (union_subset subset_closure fun y hy => (𝔐.torus_subset_closure i hy).1)
    have hb : IsPreconnected (𝔐.part i ∪ 𝔐.torus i) := (hP i).isPreconnected.subset_closure
      subset_union_left (union_subset subset_closure fun y hy => (𝔐.torus_subset_closure i hy).2)
    rw [show range 𝔐.innerFibre ∪ (𝔐.torus i ∪ 𝔐.part i) =
      (range 𝔐.innerFibre ∪ 𝔐.torus i) ∪ (𝔐.part i ∪ 𝔐.torus i) by ext; simp only [mem_union]; tauto]
    exact ha.union x (Or.inr hx) (Or.inr hx) hb
  have := hJ.to_subtype
  rw [show 𝔐.union J = ⋃ i : J, (range 𝔐.innerFibre ∪ (𝔐.torus i.1 ∪ 𝔐.part i.1)) by
    rw [← union_iUnion, union, iUnion_subtype]]
  exact isPreconnected_iUnion ⟨c, mem_iInter.2 fun _ => Or.inl hc⟩ fun i => h1 i

variable {v : ι → ℝ} (hv : ∀ i, HasHyperbolicVolume ↥(tubeCore (σ i))ᶜ (v i))

include hv in
/-- The boundary torus, collapsed to a copy, is π₁-injective. -/
theorem injective_map_retract_boundary (i : ι) (p : Torus) :
    Injective (FundamentalGroup.map ((𝔐.retract i).comp hτ.exteriorTorusMap) p) := by
  rw [show (𝔐.retract i).comp hτ.exteriorTorusMap =
    (hσ i).torusInCompl.comp ⟨𝔐.coord i, (𝔐.coord i).continuous⟩ from
    ContinuousMap.ext (𝔐.retract_boundary i)]
  exact fundamentalGroup_map_injective_comp ((hσ i).injective_map_torusInCompl (hv i) _)
    (fundamentalGroup_map_injective_of_leftInverse (f := ⟨𝔐.coord i, (𝔐.coord i).continuous⟩)
      ⟨(𝔐.coord i).symm, (𝔐.coord i).symm.continuous⟩
      (ContinuousMap.ext fun x => (𝔐.coord i).symm_apply_apply x) p)

include hv in
/-- No union of the product with some copies is hyperbolic. -/
theorem not_isHyperbolic_union [Finite ι] [Nontrivial ι] {J : Set ι} (hJ : J.Nonempty) :
    ¬IsHyperbolicThreeManifold (manifoldInterior 3 ↥(𝔐.union J)) := by
  intro h
  obtain ⟨i, hi⟩ := hJ
  obtain ⟨j, hji⟩ := exists_ne i
  have hint := hτ.manifoldInterior_compl_range_torus
  have hQ : IsHyperbolicThreeManifold ↥(𝔐.union J) := IsHyperbolicThreeManifold.congr h
    ((Homeomorph.setCongr (manifoldInterior_eq_univ_of_isOpen hint (𝔐.isOpen_union J))).trans
      (Homeomorph.Set.univ _))
  have : PathConnectedSpace ↥𝔐.pattern.body :=
    isPathConnected_iff_pathConnectedSpace.1 𝔐.pattern.isPathConnected
  let g : C(↥𝔐.pattern.body × Circle, ↥(𝔐.union J)) :=
    ⟨fun p => ⟨𝔐.innerFibre p, Or.inl (mem_range_self p)⟩, by fun_prop⟩
  let r : ∀ k, C(↥(𝔐.union J), ↥(tubeCore (σ k))ᶜ) := fun k => (𝔐.retract k).comp
    ⟨fun x => x.1.1, continuous_subtype_val.comp continuous_subtype_val⟩
  let c : ι → C(Circle, ↥𝔐.pattern.body) := fun k =>
    ⟨fun z => ⟨_, 𝔐.pattern.collar_mem k z 1 one_ne_zero⟩, by fun_prop⟩
  let L₀ : ∀ k, ι → C(Circle × Circle, ↥(tubeCore (σ k))ᶜ) := fun k l => (𝔐.retract k).comp
    (𝔐.fibre.comp ⟨fun p : Torus =>
      (⟨𝔐.pattern.circle l p.1, 𝔐.pattern.circle_mem_domain l p.1⟩, p.2), by fun_prop⟩)
  have hL : ∀ k l, ((r k).comp (g.comp (torusOver (c l)))).Homotopic (L₀ k l) := fun k l => by
    refine ⟨{
      toFun := fun x => 𝔐.retract k
        (𝔐.fibre (𝔐.collarDomain l (x.2.1, unitInterval.symm x.1), x.2.2))
      continuous_toFun := by fun_prop
      map_zero_left := fun x => ?_
      map_one_left := fun x => ?_ }⟩
    · rw [unitInterval.symm_zero]
      rfl
    · rw [unitInterval.symm_one]
      rfl
  have hinj : ∀ k, Injective
      (FundamentalGroup.map ((r k).comp (g.comp (torusOver (c k)))) (1, 1)) := fun k => by
    refine fundamentalGroup_map_injective_of_homotopic (hL k k).symm ?_
    have h0 : L₀ k k = ((𝔐.retract k).comp (𝔐.piece k)).comp
        ((hσ k).exteriorTorusMap.comp ⟨𝔐.coord k, (𝔐.coord k).continuous⟩) :=
      ContinuousMap.ext fun p => congrArg (𝔐.retract k) (𝔐.fibre_circle k p.1 p.2)
    rw [h0]
    exact fundamentalGroup_map_injective_of_homotopic
      ((𝔐.retract_piece k).symm.comp (.refl _))
      (fundamentalGroup_map_injective_comp (g := (hσ k).torusInCompl)
        ((hσ k).injective_map_torusInCompl (hv k) _)
        (fundamentalGroup_map_injective_of_leftInverse
          (f := ⟨𝔐.coord k, (𝔐.coord k).continuous⟩) ⟨(𝔐.coord k).symm, (𝔐.coord k).symm.continuous⟩
          (ContinuousMap.ext fun x => (𝔐.coord k).symm_apply_apply x) _))
  refine not_isHyperbolicThreeManifold_of_product g (r i) (r j) (c i) (c j) (hinj i) (hinj j)
    (fundamentalGroup_map_eq_one_of_homotopic ((hL i j).trans (𝔐.retract_circle i j hji.symm)) ?_) hQ
  refine (fundamentalGroup_map_comp ((𝔐.retract i).comp
    (hτ.exteriorTorusMap.comp ⟨fun w => (1, w), by fun_prop⟩))
      (⟨Prod.snd, continuous_snd⟩ : C(Circle × Circle, Circle)) firstTurn).trans ?_
  rw [map_snd_firstTurn]
  exact map_one _

include hv in
/-- No union of the product with some copies is Seifert fibred. -/
theorem not_isSeifertFibred_union [Finite ι] {J : Set ι} (hJ : J.Nonempty) :
    ¬IsSeifertFibred ↥(𝔐.union J) := by
  obtain ⟨j, hj⟩ := id hJ
  have hint := hτ.manifoldInterior_compl_range_torus
  have : ConnectedSpace ↥(𝔐.union J) := isConnected_iff_connectedSpace.1
    (𝔐.isConnected_union hJ fun i => 𝔐.isConnected_part i (hv i))
  let r : C(↥(𝔐.union J), ↥(tubeCore (σ j))ᶜ) := (𝔐.retract j).comp
    ⟨fun x => x.1.1, continuous_subtype_val.comp continuous_subtype_val⟩
  let a : knotExterior (σ j) := (hσ j).exteriorTorusMap (1, 1)
  let k : C(knotExterior (σ j), ↥(𝔐.union J)) :=
    ⟨fun x => ⟨𝔐.innerPiece j x, 𝔐.range_innerPiece_subset_union hj (mem_range_self x)⟩,
      by fun_prop⟩
  have hr : Surjective (FundamentalGroup.map r (k a)) := fun y => by
    obtain ⟨z, hz⟩ := fundamentalGroup_map_surjective_of_homotopic (f := r.comp k)
      (g := knotExteriorToCompl (σ j)) (𝔐.retract_piece j)
      ((hσ j).bijective_map_knotExteriorToCompl a).2 y
    exact ⟨_, (fundamentalGroup_map_comp r k z).symm.trans hz⟩
  -- a short collar of the boundary torus
  obtain ⟨c, -, hc, hc0, -, -, -, -⟩ := hτ.exists_collar
  have hK : ∀ i, IsClosed (range (𝔐.piece i)) := fun i =>
    have := (hσ i).compactSpace_knotExterior
    (isCompact_range (𝔐.piece i).continuous).isClosed
  obtain ⟨δ, hδ, hU⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ (p : Torus) (t : Ici (0 : ℝ)), (t : ℝ) ≤ δ →
      c (p, t) ∉ ⋃ i, range (𝔐.piece i) := by
    obtain ⟨u, w, -, hw, hu, hw0, huw⟩ := generalized_tube_lemma (isCompact_univ (X := Torus))
      (isCompact_singleton (x := (⟨0, self_mem_Ici⟩ : Ici (0 : ℝ))))
      (((isClosed_iUnion_of_finite hK).isOpen_compl).preimage c.continuous) (by
        rintro ⟨p, t⟩ ⟨-, rfl : t = _⟩
        rw [mem_preimage, hc0, mem_compl_iff, mem_iUnion]
        rintro ⟨i, x, hx⟩
        exact 𝔐.piece_notMem_range_torus i x ⟨p, hx.symm⟩)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hw _ (hw0 rfl)
    refine ⟨ε / 2, half_pos hε, fun p t ht => huw ⟨hu (mem_univ p), hball ?_⟩⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg t.2.out]
    exact ht.trans_lt (half_lt_self hε)
  let sc : C(Torus × Ioc (0 : ℝ) 1, Torus × Ici (0 : ℝ)) :=
    ⟨fun x => (x.1, ⟨δ * x.2, mem_Ici.2 (mul_nonneg hδ.le x.2.2.1.le)⟩), by fun_prop⟩
  have hsc : ∀ x, ((sc x).2 : ℝ) ≤ δ := fun x => mul_le_of_le_one_right hδ.le x.2.2.2
  have hoff : ∀ x, c (sc x) ∈ (range hτ.exteriorTorusMap)ᶜ := fun x => by
    rintro ⟨p, hp⟩
    rw [← hc0] at hp
    have := congrArg Subtype.val (Prod.ext_iff.1 (hc.injective hp)).2
    exact (mul_pos hδ x.2.2.1).ne this
  have hin : ∀ x, (⟨c (sc x), hoff x⟩ : ↥(range hτ.exteriorTorusMap)ᶜ) ∈ range 𝔐.innerFibre :=
    fun x => (𝔐.mem_range_innerFibre_or _).resolve_right fun ⟨i, y, hy⟩ =>
      hU _ _ (hsc x) (mem_iUnion.2 ⟨i, y, congrArg Subtype.val hy⟩)
  let e : C(Torus × Ioc (0 : ℝ) 1, ↥(𝔐.union J)) :=
    ⟨fun x => ⟨⟨c (sc x), hoff x⟩, Or.inl (hin x)⟩, by fun_prop⟩
  let out : ↥(𝔐.union J) → knotExterior τ := fun x => x.1.1
  have hout : Continuous out := continuous_subtype_val.comp continuous_subtype_val
  have hscE : IsEmbedding sc :=
    IsEmbedding.id.prodMap (IsEmbedding.of_comp
      (f := fun t : Ioc (0 : ℝ) 1 => (⟨δ * t, mem_Ici.2 (mul_nonneg hδ.le t.2.1.le)⟩ : Ici (0 : ℝ)))
      (g := Subtype.val) (by fun_prop) continuous_subtype_val
      (((Homeomorph.mulLeft₀ δ hδ.ne').isEmbedding).comp IsEmbedding.subtypeVal))
  have hrange : ∀ (P : ℝ → Prop),
      out ⁻¹' (c '' {q | P q.2 ∧ (q.2 : ℝ) ≤ δ}) = e '' {x | P (δ * x.2)} := fun P => by
    ext y
    constructor
    · rintro ⟨⟨p, t⟩, ⟨hP, ht⟩, hy⟩
      have ht0 : (0 : ℝ) < t := lt_of_le_of_ne t.2.out fun h => by
        have : c (p, t) ∈ range hτ.exteriorTorusMap :=
          ⟨p, (hc0 p).symm.trans (congrArg c (Prod.ext rfl (Subtype.ext h)))⟩
        exact y.1.2 (show out y ∈ range hτ.exteriorTorusMap from hy ▸ this)
      have hs : (t : ℝ) / δ ∈ Ioc (0 : ℝ) 1 := ⟨div_pos ht0 hδ, (div_le_one hδ).2 ht⟩
      have hts : δ * ((t : ℝ) / δ) = t := mul_div_cancel₀ _ hδ.ne'
      refine ⟨(p, ⟨_, hs⟩), by simpa [hts] using hP, Subtype.ext (Subtype.ext ?_)⟩
      show c (sc (p, ⟨_, hs⟩)) = out y
      exact (congrArg c (show sc (p, ⟨_, hs⟩) = (p, t) from
        Prod.ext rfl (Subtype.ext hts))).trans hy
    · rintro ⟨x, hx, rfl⟩
      exact ⟨sc x, ⟨hx, hsc x⟩, rfl⟩
  have he : IsClosedEmbedding e := by
    refine ⟨IsEmbedding.of_comp e.continuous hout (hc.isEmbedding.comp hscE), ?_⟩
    have h := hrange fun _ => True
    simp only [true_and, ofPred_true, image_univ] at h
    rw [← h]
    have hcompact : IsCompact {q : Torus × Ici (0 : ℝ) | (q.2 : ℝ) ≤ δ} := by
      let f : Torus × Icc (0 : ℝ) δ → Torus × Ici (0 : ℝ) := fun q => (q.1, ⟨q.2, q.2.2.1⟩)
      refine (congrArg IsCompact ?_).mp (isCompact_range (f := f) (by fun_prop))
      ext q
      exact ⟨fun ⟨r, hr⟩ => hr ▸ r.2.2.2, fun hq => ⟨(q.1, ⟨q.2, q.2.2, hq⟩), rfl⟩⟩
    exact (hcompact.image c.continuous).isClosed.preimage hout
  have ho : IsOpen (e '' {x | (x.2 : ℝ) < 1}) := by
    have h := hrange fun t => t < δ
    simp only [mul_lt_iff_lt_one_right hδ] at h
    rw [← h]
    refine (hc.isOpenMap _ ?_).preimage hout
    have : {q : Torus × Ici (0 : ℝ) | (q.2 : ℝ) < δ ∧ (q.2 : ℝ) ≤ δ} = {q | (q.2 : ℝ) < δ} :=
      Set.ext fun q => ⟨And.left, fun hq => ⟨hq, le_of_lt hq⟩⟩
    rw [this]
    exact isOpen_lt (by fun_prop) continuous_const
  refine not_isSeifertFibred_of_torusEnd (manifoldInterior_eq_univ_of_isOpen hint
    (𝔐.isOpen_union J)) (hv j) (hσ j).isOrientableManifold_compl_tubeCore r (k a) hr e he ho
    fun p => ?_
  let pr : C(Torus × Ioc (0 : ℝ) 1, Torus) := ⟨Prod.fst, continuous_fst⟩
  have hhom : (((𝔐.retract j).comp hτ.exteriorTorusMap).comp pr).Homotopic (r.comp e) := by
    refine ⟨{
      toFun := fun x => 𝔐.retract j (c (x.2.1,
        ⟨(x.1 : ℝ) * (δ * x.2.2), mem_Ici.2 (mul_nonneg x.1.2.1 (mul_nonneg hδ.le x.2.2.2.1.le))⟩))
      continuous_toFun := by fun_prop
      map_zero_left := fun x => ?_
      map_one_left := fun x => ?_ }⟩
    · refine congrArg (𝔐.retract j) (Eq.trans (congrArg c ?_) (hc0 x.1))
      exact Prod.ext rfl (Subtype.ext (zero_mul _))
    · exact congrArg (𝔐.retract j) (congrArg c (Prod.ext rfl (Subtype.ext (by simp [sc]))))
  have hpr : Injective (FundamentalGroup.map pr p) := by
    let one : C(Torus, Torus × Ioc (0 : ℝ) 1) := ⟨fun q => (q, ⟨1, by norm_num⟩), by fun_prop⟩
    refine fundamentalGroup_map_injective_of_comp (g := one)
      (fundamentalGroup_map_injective_of_homotopic ?_ (fundamentalGroup_map_id_injective p))
    refine ⟨{
      toFun := fun x => (x.2.1, ⟨(1 - (x.1 : ℝ)) * x.2.2 + x.1,
        by
          have h1 := x.1.2.1
          have h2 := x.1.2.2
          have h3 := x.2.2.2.1
          have h4 := x.2.2.2.2
          constructor <;> nlinarith⟩)
      continuous_toFun := by fun_prop
      map_zero_left := fun x => Prod.ext rfl (Subtype.ext (by simp))
      map_one_left := fun x => Prod.ext rfl (Subtype.ext (by simp [one])) }⟩
  exact fundamentalGroup_map_injective_of_homotopic hhom
    (fundamentalGroup_map_injective_comp (𝔐.injective_map_retract_boundary hv j _) hpr)

include 𝔐 hv in
/-- The volume along the geometric decomposition of a model with at least two hyperbolic copies
is the sum of their volumes. -/
theorem hasJSJVolume [Fintype ι] [Nontrivial ι] :
    HasJSJVolume ↥(tubeCore τ)ᶜ (∑ i, v i) := by
  obtain ⟨φ⟩ := hτ.nonempty_homeomorph_compl_range_torus
  refine HasJSJVolume.congr ?_ φ.symm
  exact hasJSJVolume_of_central_piece 𝔐.torus 𝔐.part (range 𝔐.innerFibre)
    (fun i => 𝔐.isIncompressibleTorus i (hv i))
    (fun i j h => (𝔐.disjoint_range_innerPiece h).mono (𝔐.torus_subset_range i)
      (𝔐.torus_subset_range j))
    𝔐.isOpen_part (fun i => 𝔐.isConnected_part i (hv i))
    (fun i j h => (𝔐.disjoint_range_innerPiece h).mono (𝔐.part_subset_range i)
      (𝔐.part_subset_range j))
    𝔐.isOpen_range_innerFibre 𝔐.isConnected_range_innerFibre
    (fun i => (𝔐.disjoint_innerFibre_range i).mono_right (𝔐.part_subset_range i))
    𝔐.innerFibre_union_iUnion_part 𝔐.torus_subset_closure
    𝔐.isOpen_innerFibre_union_torus_union_part 𝔐.isSeifertFibred_range_innerFibre
    (fun i => (𝔐.hasHyperbolicVolume_part i (hv i)).isHyperbolicThreeManifold)
    (fun i => 𝔐.not_isSeifertFibred_part i (hv i))
    (fun i => 𝔐.hasHyperbolicVolume_part i (hv i))
    fun J hJ => ⟨𝔐.not_isSeifertFibred_union hv hJ, 𝔐.not_isHyperbolic_union hv hJ⟩

end CompositeExterior.Model

end Canon

end
