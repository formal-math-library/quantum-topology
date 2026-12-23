import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.VectorBundle.Constructions
import Canon.Lemmas.Topology.OrthonormalFrameTrivial
import Canon.Lemmas.Topology.VectorBundleSum
import Canon.Topology.VectorBundle.Classical.Basic

/-!
# The orthogonal complement of a nowhere vanishing section

Let `E` be a real vector bundle of rank `n` with inner product over `B`, let `f : Y → B` be
continuous and let `s` be a continuous nowhere vanishing section of the pullback `f *ᵖ E`.

* `Bundle.isVectorSubbundle_orthogonal`: the orthogonal complements of the vectors `s y` are a
  vector subbundle of rank `n - 1` of the pullback.
* `Bundle.orthogonalSplitting`: the sum of this subbundle with the trivial line bundle is
  isomorphic to the pullback by `(w, t) ↦ w + t • s y`.
-/

open Bundle Topology

noncomputable section

namespace Bundle

variable {B : Type*} [TopologicalSpace B] {n : ℕ} {E : B → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
  {Y : Type*} [TopologicalSpace Y] (f : C(Y, B)) (s : ∀ y, E (f y))

/-- The orthogonal complement of the vector `s y` in the fibre of `f *ᵖ E` over `y`. -/
def orthogonalComplementAt (y : Y) : Submodule ℝ ((⇑f *ᵖ E) y) :=
  ((Submodule.span ℝ {s y}).orthogonal : Submodule ℝ (E (f y)))

theorem mem_orthogonalComplementAt {y : Y} {w : E (f y)} :
    w ∈ orthogonalComplementAt f s y ↔ inner ℝ (s y) w = (0 : ℝ) :=
  Submodule.mem_orthogonal_singleton_iff_inner_right

variable {f s}

omit [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] in
/-- A map into the total space of the orthogonal complements is continuous as soon as its base
point and its vector, as a point of the total space of `E`, are continuous. -/
theorem continuous_into_complement {F₀ Z : Type*} [TopologicalSpace Z]
    {g : Z → TotalSpace F₀ (VectorSubbundle.Fiber (EuclideanSpace ℝ (Fin n))
      (orthogonalComplementAt f s))}
    (h1 : Continuous fun z => (g z).proj)
    (h2 : Continuous fun z => (⟨f (g z).proj, (g z).snd.1⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin n)) E)) : Continuous g :=
  continuous_induced_rng.2 ((inducing_pullbackTotalSpaceEmbedding
    (F := EuclideanSpace ℝ (Fin n)) (E := E) ⇑f).continuous_iff.2 (h1.prodMk h2))

omit [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] in
/-- The base point of a point of the total space of the orthogonal complements is continuous. -/
theorem continuous_complement_proj {F₀ : Type*} :
    Continuous fun q : TotalSpace F₀ (VectorSubbundle.Fiber (EuclideanSpace ℝ (Fin n))
      (orthogonalComplementAt f s)) => q.proj :=
  (Pullback.continuous_proj (EuclideanSpace ℝ (Fin n)) E ⇑f).comp
    (continuous_induced_dom (f := VectorSubbundle.inclusion))

omit [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] in
/-- The vector of a point of the total space of the orthogonal complements is continuous. -/
theorem continuous_complement_val {F₀ : Type*} :
    Continuous fun q : TotalSpace F₀ (VectorSubbundle.Fiber (EuclideanSpace ℝ (Fin n))
      (orthogonalComplementAt f s)) =>
        (⟨f q.proj, q.snd.1⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) :=
  (Pullback.continuous_lift (EuclideanSpace ℝ (Fin n)) E ⇑f).comp
    (continuous_induced_dom (f := VectorSubbundle.inclusion))

variable (f s) (hs : Continuous fun y => (⟨f y, s y⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E))
  (hne : ∀ y, s y ≠ 0)

include hs hne in
/-- Near each point the orthogonal complements have a chart that is linear on the fibres. -/
theorem exists_linear_trivialization_orthogonal (y₀ : Y) :
    ∃ e : Trivialization (EuclideanSpace ℝ (Fin (n - 1)))
        (π (EuclideanSpace ℝ (Fin (n - 1)))
          (VectorSubbundle.Fiber (EuclideanSpace ℝ (Fin n)) (orthogonalComplementAt f s))),
      e.IsLinear ℝ ∧ y₀ ∈ e.baseSet := by
  obtain ⟨U, hU, hy₀, S, hS⟩ :=
    OrthonormalFrameB.exists_continuousOn_frames (n := n) (E := E) (f y₀)
  set c : Y → EuclideanSpace ℝ (Fin n) := fun y => (S (f y)).repr (s y) with hc
  set c₀ := c y₀
  have hc₀ : c₀ ≠ 0 := fun h => hne y₀ ((S (f y₀)).repr.map_eq_zero_iff.1 h)
  have hc₀' : inner ℝ c₀ c₀ ≠ (0 : ℝ) := inner_self_ne_zero.2 hc₀
  have hcU : ContinuousOn c (f ⁻¹' U) := by
    refine (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).isInducing.continuousOn_iff.mpr ?_
    refine continuousOn_pi.mpr fun i => ?_
    refine (ContinuousOn.inner_bundle (F := EuclideanSpace ℝ (Fin n)) (E := E)
      (b := fun y => f y) (v := fun y => S (f y) i) (w := s)
      ((hS i).comp f.continuous.continuousOn fun y hy => hy) hs.continuousOn).congr ?_
    intro y _
    exact OrthonormalBasis.repr_apply_apply _ _ _
  let W : Set Y := f ⁻¹' U ∩ (fun y => inner ℝ (c y) c₀) ⁻¹' {r : ℝ | r ≠ 0}
  have hW : IsOpen W :=
    (hcU.inner continuousOn_const).isOpen_inter_preimage (hU.preimage f.continuous) isOpen_ne
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (Submodule.span ℝ {c₀})ᗮ
  have hK : Module.finrank ℝ K = n - 1 := by
    have h := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {c₀})
    rw [finrank_span_singleton hc₀, finrank_euclideanSpace, Fintype.card_fin] at h
    change Module.finrank ℝ (Submodule.span ℝ {c₀})ᗮ = n - 1
    omega
  let L : K ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n - 1)) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hK, finrank_euclideanSpace, Fintype.card_fin])
  have hL : Continuous L := L.toLinearMap.continuous_of_finiteDimensional
  have hLs : Continuous L.symm := L.symm.toLinearMap.continuous_of_finiteDimensional
  let P : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] K :=
    { toFun := fun z => ⟨z - (inner ℝ c₀ z / inner ℝ c₀ c₀) • c₀, by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
          inner_smul_right, div_mul_cancel₀ _ hc₀', sub_self]⟩
      map_add' := fun a b => Subtype.ext (by
        simp only [Submodule.coe_add, inner_add_right, add_div, add_smul]; abel)
      map_smul' := fun r a => Subtype.ext (by
        simp only [SetLike.val_smul, inner_smul_right, mul_div_assoc, mul_smul, smul_sub,
          RingHom.id_apply]) }
  have hP : Continuous P := P.continuous_of_finiteDimensional
  -- the vector of the fibre over `y` whose coordinates project to `k`
  let lift : ∀ y : Y, K → EuclideanSpace ℝ (Fin n) := fun y k =>
    (k : EuclideanSpace ℝ (Fin n)) - (inner ℝ (c y) k.1 / inner ℝ (c y) c₀) • c₀
  have hlift : ∀ (y : Y) (k : K), inner ℝ (c y) c₀ ≠ (0 : ℝ) →
      inner ℝ (s y) ((S (f y)).repr.symm (lift y k)) = (0 : ℝ) := by
    intro y k hy
    rw [← (S (f y)).repr.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
    change inner ℝ (c y) (lift y k) = 0
    rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ hy, sub_self]
  classical
  let back : ∀ y : Y, EuclideanSpace ℝ (Fin (n - 1)) → orthogonalComplementAt f s y := fun y a =>
    if hy : inner ℝ (c y) c₀ ≠ (0 : ℝ) then
      ⟨(S (f y)).repr.symm (lift y (L.symm a)),
        (mem_orthogonalComplementAt f s).2 (hlift y (L.symm a) hy)⟩
    else 0
  refine ⟨{
    toFun := fun q => (q.proj, L (P ((S (f q.proj)).repr q.snd.1)))
    invFun := fun r => ⟨r.1, back r.1 r.2⟩
    source := TotalSpace.proj ⁻¹' W
    target := W ×ˢ Set.univ
    map_source' := fun q hq => ⟨hq, Set.mem_univ _⟩
    map_target' := fun r hr => hr.1
    left_inv' := ?_
    right_inv' := ?_
    open_source := hW.preimage continuous_complement_proj
    open_target := hW.prod isOpen_univ
    continuousOn_toFun := ?_
    continuousOn_invFun := ?_
    baseSet := W
    open_baseSet := hW
    source_eq := rfl
    target_eq := rfl
    proj_toFun := fun _ _ => rfl }, ⟨fun y _ => ⟨?_, ?_⟩⟩, hy₀, ?_⟩
  · rintro ⟨y, w⟩ hy
    have hy' : inner ℝ (c y) c₀ ≠ (0 : ℝ) := hy.2
    refine TotalSpace.mk_inj.2 (Subtype.ext ?_)
    simp only [back, dif_pos hy', LinearEquiv.symm_apply_apply]
    have hz : inner ℝ (c y) ((S (f y)).repr w.1) = (0 : ℝ) :=
      ((S (f y)).repr.inner_map_map _ _).trans ((mem_orthogonalComplementAt f s).1 w.2)
    refine ((S (f y)).repr.symm_apply_eq).2 ?_
    simp only [lift, P, LinearMap.coe_mk, AddHom.coe_mk, inner_sub_right, inner_smul_right, hz,
      zero_sub, neg_div, mul_div_assoc, div_self hy', mul_one]
    rw [neg_smul, sub_neg_eq_add, sub_add_cancel]
  · rintro ⟨y, a⟩ ⟨hy, -⟩
    have hy' : inner ℝ (c y) c₀ ≠ (0 : ℝ) := hy.2
    refine Prod.ext rfl ?_
    change L (P ((S (f y)).repr (back y a).1)) = a
    rw [show (back y a).1 = (S (f y)).repr.symm (lift y (L.symm a)) from
      congrArg Subtype.val (dif_pos hy'), LinearIsometryEquiv.apply_symm_apply,
      ← LinearEquiv.eq_symm_apply]
    refine Subtype.ext ?_
    have hk : inner ℝ c₀ (L.symm a).1 = (0 : ℝ) :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.1 (L.symm a).2
    simp only [lift, P, LinearMap.coe_mk, AddHom.coe_mk, inner_sub_right, inner_smul_right, hk,
      zero_sub, neg_div, mul_div_assoc, div_self hc₀', mul_one]
    rw [neg_smul, sub_neg_eq_add, sub_add_cancel]
  · refine continuous_complement_proj.continuousOn.prodMk ?_
    refine hL.comp_continuousOn (hP.comp_continuousOn ?_)
    refine (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).isInducing.continuousOn_iff.mpr ?_
    refine continuousOn_pi.mpr fun i => ?_
    refine (ContinuousOn.inner_bundle (F := EuclideanSpace ℝ (Fin n)) (E := E)
      (b := fun q : TotalSpace (EuclideanSpace ℝ (Fin (n - 1)))
        (VectorSubbundle.Fiber (EuclideanSpace ℝ (Fin n)) (orthogonalComplementAt f s)) =>
          f q.proj)
      (v := fun q => S (f q.proj) i) (w := fun q => q.snd.1)
      ((hS i).comp (f.continuous.comp continuous_complement_proj).continuousOn
        fun q hq => hq.1)
      continuous_complement_val.continuousOn).congr ?_
    intro q _
    exact OrthonormalBasis.repr_apply_apply _ _ _
  · rw [continuousOn_iff_continuous_domRestrict]
    have hk : Continuous fun r : ↥(W ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin (n - 1))))) =>
        (L.symm r.1.2 : EuclideanSpace ℝ (Fin n)) :=
      continuous_subtype_val.comp (hLs.comp (continuous_snd.comp continuous_subtype_val))
    have hy : Continuous fun r : ↥(W ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin (n - 1))))) =>
        c r.1.1 :=
      hcU.comp_continuous (continuous_fst.comp continuous_subtype_val) fun r => r.2.1.1
    have hl : Continuous fun r : ↥(W ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin (n - 1))))) =>
        lift r.1.1 (L.symm r.1.2) :=
      hk.sub (((hy.inner hk).div (hy.inner continuous_const) fun r => r.2.1.2).smul
        continuous_const)
    refine continuous_into_complement (continuous_fst.comp continuous_subtype_val) ?_
    have h := continuous_totalSpace_sum_smul (F := EuclideanSpace ℝ (Fin n)) (E := E)
      (Y := ↥(W ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin (n - 1))))))
      (Finset.univ : Finset (Fin n)) (f := fun r => f r.1.1)
      (f.continuous.comp (continuous_fst.comp continuous_subtype_val))
      (c := fun i r => lift r.1.1 (L.symm r.1.2) i) (v := fun i r => S (f r.1.1) i)
      (fun i _ => (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).comp hl)
      (fun i _ => (hS i).comp_continuous
        (f.continuous.comp (continuous_fst.comp continuous_subtype_val)) fun r => r.2.1.1)
    refine h.congr fun r => ?_
    refine congrArg (TotalSpace.mk (f r.1.1)) ?_
    rw [(S (f r.1.1)).sum_repr_symm]
    change _ = (back r.1.1 r.1.2).1
    simp only [back]
    rw [dif_pos (show inner ℝ (c r.1.1) c₀ ≠ (0 : ℝ) from r.2.1.2)]
  · intro a b
    change L (P ((S (f y)).repr ((show E (f y) from a.1) + (show E (f y) from b.1)))) =
      L (P ((S (f y)).repr (show E (f y) from a.1))) +
        L (P ((S (f y)).repr (show E (f y) from b.1)))
    rw [map_add, map_add, map_add]
  · intro r a
    change L (P ((S (f y)).repr (r • (show E (f y) from a.1)))) =
      r • L (P ((S (f y)).repr (show E (f y) from a.1)))
    rw [map_smul, map_smul, map_smul]
  · exact hc₀'

omit [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] in
/-- The fibre over a point has the subspace topology of the total space of the complements. -/
theorem isInducing_mk_complement {F₀ : Type*} (y : Y) :
    IsInducing (TotalSpace.mk y : VectorSubbundle.Fiber (EuclideanSpace ℝ (Fin n))
      (orthogonalComplementAt f s) y → TotalSpace F₀ _) :=
  (IsInducing.mk rfl : IsInducing (VectorSubbundle.inclusion (F₀ := F₀)
      (F := EuclideanSpace ℝ (Fin n)) (S := orthogonalComplementAt f s))).of_comp_iff.1
    ((FiberBundle.totalSpaceMk_isInducing (EuclideanSpace ℝ (Fin n)) (⇑f *ᵖ E) y).comp
      IsInducing.subtypeVal)

include hs hne in
/-- **The orthogonal complement of a nowhere vanishing section is a vector subbundle.**  Its
model fibre is `ℝ^(n - 1)`, and its topology is that of a subspace of the pullback. -/
theorem isVectorSubbundle_orthogonal :
    IsVectorSubbundle ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin (n - 1)))
      (orthogonalComplementAt f s) := by
  choose e he hmem using exists_linear_trivialization_orthogonal f s hs hne
  let fb : FiberBundle (EuclideanSpace ℝ (Fin (n - 1)))
      (VectorSubbundle.Fiber (EuclideanSpace ℝ (Fin n)) (orthogonalComplementAt f s)) :=
    { totalSpaceMk_isInducing' := isInducing_mk_complement f s
      trivializationAtlas' := {t | t.IsLinear ℝ}
      trivializationAt' := e
      mem_baseSet_trivializationAt' := hmem
      trivialization_mem_atlas' := he }
  refine ⟨fb, { trivialization_linear' := fun t ht => ht.out
                continuousOn_coordChange' := fun t t' ht ht' => ?_ }⟩
  have : t.IsLinear ℝ := ht.out
  have : t'.IsLinear ℝ := ht'.out
  refine continuousOn_clm_apply.2 fun a => ?_
  refine ((t'.continuousOn_toFun.comp (t.continuousOn_invFun.comp
    (continuous_id.prodMk (continuous_const (y := a))).continuousOn fun y hy => ?_) fun y hy => ?_).snd).congr
      fun y hy => ?_
  · exact t.target_eq ▸ ⟨hy.1, Set.mem_univ a⟩
  · rw [t'.source_eq]
    change (t.toPartialEquiv.symm (y, a)).proj ∈ t'.baseSet
    have : (t.toOpenPartialHomeomorph.symm (y, a)).proj = y := t.proj_symm_apply' hy.1
    exact this.symm ▸ hy.2
  · exact Trivialization.coordChangeL_apply' t t' hy a

/-- **The splitting along a nowhere vanishing section.**  The sum of the orthogonal complement
of `s` with the trivial line bundle is isomorphic to the pullback by `(w, t) ↦ w + t • s y`. -/
def orthogonalSplitting :
    VectorBundleIso ℝ (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)
      (VectorSubbundle.Fiber (EuclideanSpace ℝ (Fin n)) (orthogonalComplementAt f s) ×ᵇ
        Trivial Y ℝ)
      (EuclideanSpace ℝ (Fin n)) (⇑f *ᵖ E) where
  fiberEquiv y :=
    { toFun := fun q => ((show E (f y) from q.1.1) + (show ℝ from q.2) • s y : E (f y))
      invFun := fun u =>
        (⟨(show E (f y) from u) - (inner ℝ (s y) (show E (f y) from u) / inner ℝ (s y) (s y)) • s y, by
          refine (mem_orthogonalComplementAt f s).2 ?_
          rw [inner_sub_right, inner_smul_right,
            div_mul_cancel₀ _ (inner_self_ne_zero.2 (hne y)), sub_self]⟩,
          inner ℝ (s y) (show E (f y) from u) / inner ℝ (s y) (s y))
      map_add' := fun a b => by
        change ((show E (f y) from a.1.1) + (show E (f y) from b.1.1)) + ((show ℝ from a.2) + (show ℝ from b.2)) • s y = _
        rw [add_smul]
        abel
      map_smul' := fun r a => by
        change (r • (show E (f y) from a.1.1)) + (r * (show ℝ from a.2)) • s y = _
        rw [mul_smul, ← smul_add]
        rfl
      left_inv := fun q => by
        have h : inner ℝ (s y) ((show E (f y) from q.1.1) + (show ℝ from q.2) • s y) / inner ℝ (s y) (s y) =
            (show ℝ from q.2) := by
          rw [inner_add_right, inner_smul_right, (mem_orthogonalComplementAt f s).1 q.1.2,
            zero_add, mul_div_assoc, div_self (inner_self_ne_zero.2 (hne y)), mul_one]
        refine Prod.ext (Subtype.ext ?_) h
        change (show E (f y) from q.1.1) + (show ℝ from q.2) • s y - _ • s y = _
        rw [h, add_sub_cancel_right]
      right_inv := fun u => sub_add_cancel (show E (f y) from u) _ }
  continuous_toFun := by
    refine (inducing_pullbackTotalSpaceEmbedding (F := EuclideanSpace ℝ (Fin n)) (E := E)
      ⇑f).continuous_iff.2 ?_
    have h := continuous_induced_dom (t := inferInstance) (f := fun p : TotalSpace (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)
      (VectorSubbundle.Fiber (EuclideanSpace ℝ (Fin n)) (orthogonalComplementAt f s) ×ᵇ
        Trivial Y ℝ) =>
      ((⟨p.1, p.2.1⟩ : TotalSpace (EuclideanSpace ℝ (Fin (n - 1))) _),
        (⟨p.1, p.2.2⟩ : TotalSpace ℝ (Trivial Y ℝ))))
    have hp := continuous_complement_proj.comp (continuous_fst.comp h)
    refine hp.prodMk ?_
    have hsum := continuous_totalSpace_sum_smul (F := EuclideanSpace ℝ (Fin n)) (E := E)
      (Y := TotalSpace (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)
        (VectorSubbundle.Fiber (EuclideanSpace ℝ (Fin n)) (orthogonalComplementAt f s) ×ᵇ
          Trivial Y ℝ))
      (Finset.univ : Finset (Fin 2)) (f := fun p => f p.1) (f.continuous.comp hp)
      (c := ![fun _ => 1, fun p => p.2.2]) (v := ![fun p => p.2.1.1, fun p => s p.1])
      (fun i _ => by
        fin_cases i
        · exact continuous_const
        · exact continuous_snd.comp
            ((Trivial.homeomorphProd Y ℝ).continuous.comp (continuous_snd.comp h)))
      (fun i _ => by
        fin_cases i
        · exact continuous_complement_val.comp (continuous_fst.comp h)
        · exact hs.comp hp)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul] at hsum
    exact hsum
  continuous_invFun := by
    have hp := Pullback.continuous_proj (EuclideanSpace ℝ (Fin n)) E ⇑f
    have hu := Pullback.continuous_lift (EuclideanSpace ℝ (Fin n)) E ⇑f
    have ht : Continuous fun p : TotalSpace (EuclideanSpace ℝ (Fin n)) (⇑f *ᵖ E) =>
        inner ℝ (s p.1) (p.2 : E (f p.1)) / inner ℝ (s p.1) (s p.1) :=
      (Continuous.inner_bundle (F := EuclideanSpace ℝ (Fin n)) (E := E) (hs.comp hp) hu).div
        (Continuous.inner_bundle (F := EuclideanSpace ℝ (Fin n)) (E := E) (hs.comp hp)
          (hs.comp hp))
        fun p => inner_self_ne_zero.2 (hne p.1)
    refine continuous_induced_rng.2 (Continuous.prodMk ?_ ?_)
    · refine continuous_into_complement hp ?_
      have hsum := continuous_totalSpace_sum_smul (F := EuclideanSpace ℝ (Fin n)) (E := E)
        (Y := TotalSpace (EuclideanSpace ℝ (Fin n)) (⇑f *ᵖ E))
        (Finset.univ : Finset (Fin 2)) (f := fun p => f p.1) (f.continuous.comp hp)
        (c := ![fun _ => 1,
          fun p => -(inner ℝ (s p.1) (p.2 : E (f p.1)) / inner ℝ (s p.1) (s p.1))])
        (v := ![fun p => (p.2 : E (f p.1)), fun p => s p.1])
        (fun i _ => by
          fin_cases i
          · exact continuous_const
          · exact ht.neg)
        (fun i _ => by
          fin_cases i
          · exact hu
          · exact hs.comp hp)
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, neg_smul,
        ← sub_eq_add_neg] at hsum
      exact hsum
    · exact (Trivial.homeomorphProd Y ℝ).symm.continuous.comp (hp.prodMk ht)

theorem orthogonalSplitting_fiberEquiv_apply (y : Y)
    (w : VectorSubbundle.Fiber (EuclideanSpace ℝ (Fin n)) (orthogonalComplementAt f s) y)
    (t : Trivial Y ℝ y) :
    Eq (α := E (f y)) ((orthogonalSplitting f s hs hne).fiberEquiv y (w, t))
      (HAdd.hAdd (α := E (f y)) (β := E (f y)) w.1 (HSMul.hSMul (α := ℝ) t (s y))) :=
  rfl

end Bundle
