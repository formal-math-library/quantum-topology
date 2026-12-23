/-
The Euler characteristic of the level flags of a graded pair.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.NormalForm
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.SubspaceTorus
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Sweep.LevelFlags

/-!
# Level flags of a graded pair

A graded nilpotent pair has a homogeneous basis of the pattern of a diagram and of strings.  Its
torus acts on the level flags of a diagram `μ`; a fixed flag exists only when there are no
strings and the diagram is `μ`, and is then the flag of the basis.  So their Euler characteristic
is the indicator of the graded good pairs of `μ`.

## Main results

* `SkeinStructure.PlaneCurve.subspaceChi_levelFlags_graded`.
-/

open Set Module
open SkeinStructure.Constructible

noncomputable section

namespace SkeinStructure.PlaneCurve

/-- A diagram is determined by its numbers of cells of each content. -/
theorem eq_of_card_content_eq {μ ν : YoungDiagram}
    (h : ∀ c, (μ.cells.filter fun p => content p = c).card =
      (ν.cells.filter fun p => content p = c).card) : μ = ν := by
  suffices key : ∀ {μ ν : YoungDiagram}, (∀ c, (μ.cells.filter fun p => content p = c).card =
      (ν.cells.filter fun p => content p = c).card) → μ.cells ⊆ ν.cells from
    YoungDiagram.ext (Finset.Subset.antisymm (key h) (key fun c => (h c).symm))
  intro μ ν h p hp
  by_contra hn
  have hlt : (ν.cells.filter fun q => content q = content p).card <
      (μ.cells.filter fun q => content q = content p).card := by
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2
      ⟨p, by simp [hp], fun hp' => hn (Finset.mem_filter.1 hp').1⟩)
    intro q hq
    obtain ⟨hq, hqc⟩ := Finset.mem_filter.1 hq
    have hle : q.1 ≤ p.1 := by
      by_contra hlt
      refine hn (ν.up_left_mem (j1 := p.2) ?_ ?_ hq)
      · omega
      · simp only [content] at hqc
        omega
    refine Finset.mem_filter.2 ⟨μ.up_left_mem hle ?_ hp, hqc⟩
    simp only [content] at hqc
    omega
  exact (h (content p)).symm.not_lt hlt

variable {ι κ : Type}

/-- The scaling of a homogeneous basis keeps the graded pieces. -/
theorem scaleOp_mem_gradePiece [Fintype κ] {D : ℕ} {deg : ι → ZMod D} (b : Basis κ ℂ (ι → ℂ))
    (w : κ → ℤ) {d' : κ → ZMod D} (hb : ∀ q, b q ∈ gradePiece deg (d' q)) (r : ZMod D) (t : ℂ)
    {v : ι → ℂ} (hv : v ∈ gradePiece deg r) : scaleOp b w t v ∈ gradePiece deg r := by
  rw [show scaleOp b w t v = ∑ q, b.repr v q • t ^ w q • b q from b.constr_apply_fintype ℂ _ v]
  refine Submodule.sum_mem _ fun q _ => ?_
  by_cases hq : d' q = r
  · exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hq ▸ hb q))
  · simp [repr_eq_zero_of_mem_gradePiece b hb hv hq]

/-- An operator lowering the weights by `k` commutes with the scaling up to `t ^ k`. -/
theorem smul_scaleOp_comm {a : End ℂ (ι → ℂ)} (b : Basis κ ℂ (ι → ℂ)) (w : κ → ℤ) {k : ℤ}
    (ha : ∀ q, a (b q) ∈ Submodule.span ℂ (b '' {r | w r = w q - k})) {t : ℂ} (ht : t ≠ 0)
    (v : ι → ℂ) : t ^ k • scaleOp b w t (a v) = a (scaleOp b w t v) := by
  refine LinearMap.congr_fun (b.ext fun q => ?_ :
    (t ^ k) • (scaleOp b w t ∘ₗ a) = a ∘ₗ scaleOp b w t) v
  have hs : Submodule.span ℂ (b '' {r | w r = w q - k}) ≤
      LinearMap.ker (scaleOp b w t - t ^ (w q - k) • (1 : End ℂ (ι → ℂ))) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨r, hr, rfl⟩
    simp [scaleOp_basis, show w r = w q - k from hr]
  have h := hs (ha q)
  simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
    sub_eq_zero] at h
  rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply, h, scaleOp_basis, map_smul,
    smul_smul, ← zpow_add₀ ht, add_sub_cancel]

/-- A covector living in weight `0` is invariant under the scaling. -/
theorem covector_comp_scaleOp {η : Dual ℂ (ι → ℂ)} (b : Basis κ ℂ (ι → ℂ)) (w : κ → ℤ)
    (hη : ∀ q, w q ≠ 0 → η (b q) = 0) (t : ℂ) : η ∘ₗ scaleOp b w t = η := by
  refine b.ext fun q => ?_
  by_cases hq : w q = 0
  · simp [scaleOp_basis, hq]
  · simp [scaleOp_basis, hη q hq]

/-- In the coordinates of a basis the scaling is diagonal. -/
theorem coordScale_comp_tupleEquiv [Fintype κ] (b : Basis κ ℂ (ι → ℂ)) (w : κ → ℤ) (β : Type)
    (t : ℂ) : coordScale (fun z : β × κ => w z.2) t ∘ₗ (tupleEquiv β b.equivFun).toLinearMap =
      (tupleEquiv β b.equivFun).toLinearMap ∘ₗ eachFactor β (scaleOp b w t) := by
  classical
  refine LinearMap.ext fun v => funext fun z => ?_
  show t ^ w z.2 • b.equivFun (fun i => v (z.1, i)) z.2 =
    b.equivFun (scaleOp b w t fun i => v (z.1, i)) z.2
  refine LinearMap.congr_fun (b.ext fun q => ?_ :
    t ^ w z.2 • (LinearMap.proj z.2 ∘ₗ b.equivFun.toLinearMap) =
      (LinearMap.proj z.2 ∘ₗ b.equivFun.toLinearMap) ∘ₗ scaleOp b w t) _
  by_cases hq : q = z.2
  · simp [scaleOp_basis, hq]
  · simp [scaleOp_basis, hq]

variable [Fintype ι] [DecidableEq ι]

/-- The fixed subspaces in a constructible set form a constructible set. -/
theorem isConstructible_setOf_fixed (w : ι → ℤ) {S : Set (Submodule ℂ (ι → ℂ))}
    (hS : IsConstructible (subspaceCoord '' S)) :
    IsConstructible (subspaceCoord ''
      {W ∈ S | ∀ t : ℂ, t ≠ 0 → W.map (coordScale w t) = W}) := by
  classical
  convert hS.inter (isAlgebraic_setOf_forall_eval_eq_zero
    fun z : {z : ι × ι // w z.1 ≠ w z.2} => genericMatrix ι ι z.1.1 z.1.2).isConstructible using 1
  have key : ∀ (x : ι × ι × Bool → ℝ) a b,
      MvPolynomial.eval (fun j => (x j : ℂ)) (genericMatrix ι ι a b) = toMatrix x a b :=
    fun x a b => by rw [← map_genericMatrix x]; rfl
  ext x
  constructor
  · rintro ⟨W, ⟨hW, h⟩, rfl⟩
    exact ⟨⟨W, hW, rfl⟩, fun z => by rw [key]; exact (map_coordScale_eq_self_iff w W).1 h _ _ z.2⟩
  · rintro ⟨⟨W, hW, rfl⟩, h⟩
    refine ⟨W, ⟨hW, (map_coordScale_eq_self_iff w W).2 fun a b hab => ?_⟩, rfl⟩
    rw [← key]
    exact h ⟨(a, b), hab⟩

/-- A set of subspaces invariant under a torus of a basis on each factor has the Euler
characteristic of its fixed part. -/
theorem subspaceChi_eq_fixed_eachFactor [Fintype κ] [DecidableEq κ] {β : Type} [Fintype β]
    [DecidableEq β] (b : Basis κ ℂ (ι → ℂ)) (w : κ → ℤ) {S : Set (Submodule ℂ (β × ι → ℂ))}
    (hS : IsConstructible (subspaceCoord '' S))
    (hinv : ∀ t : ℂ, t ≠ 0 → ∀ P ∈ S, P.map (eachFactor β (scaleOp b w t)) ∈ S) :
    subspaceChi S =
      subspaceChi {P ∈ S | ∀ t : ℂ, t ≠ 0 → P.map (eachFactor β (scaleOp b w t)) = P} := by
  set e := tupleEquiv β b.equivFun
  set W : β × κ → ℤ := fun z => w z.2
  have hscale : ∀ (t : ℂ) (P : Submodule ℂ (β × ι → ℂ)), (P.map e.toLinearMap).map
      (coordScale W t) = (P.map (eachFactor β (scaleOp b w t))).map e.toLinearMap := fun t P => by
    rw [← Submodule.map_comp, ← Submodule.map_comp, coordScale_comp_tupleEquiv]
  have hinj : Function.Injective (Submodule.map e.toLinearMap) :=
    Submodule.map_injective_of_injective e.injective
  have hback : ∀ P : Submodule ℂ (β × ι → ℂ), (P.map e.toLinearMap).map e.symm.toLinearMap = P :=
    fun P => by rw [← Submodule.map_comp]; simp
  set F := {P ∈ S | ∀ t : ℂ, t ≠ 0 → P.map (eachFactor β (scaleOp b w t)) = P}
  have himage : {Q ∈ (fun P => P.map e.toLinearMap) '' S | ∀ t : ℂ, t ≠ 0 →
      Q.map (coordScale W t) = Q} = (fun P => P.map e.toLinearMap) '' F := by
    ext Q
    constructor
    · rintro ⟨⟨P, hP, rfl⟩, hQ⟩
      exact ⟨P, ⟨hP, fun t ht => hinj ((hscale t P).symm.trans (hQ t ht))⟩, rfl⟩
    · rintro ⟨P, ⟨hP, hfix⟩, rfl⟩
      exact ⟨⟨P, hP, rfl⟩, fun t ht => by rw [hscale, hfix t ht]⟩
  have hS' : IsConstructible (subspaceCoord '' ((fun P => P.map e.toLinearMap) '' S)) :=
    isConstructible_image_linearEquiv e hS
  have hF : IsConstructible (subspaceCoord '' F) := by
    have h := isConstructible_setOf_fixed W hS'
    rw [himage] at h
    have h' := isConstructible_image_linearEquiv e.symm h
    simpa only [image_image, hback, image_id'] using h'
  rw [← subspaceChi_image_linearEquiv e hS, ← subspaceChi_image_linearEquiv e hF,
    subspaceChi_eq_fixed W hS']
  · exact congrArg subspaceChi himage
  · rintro t ht _ ⟨P, hP, rfl⟩
    exact ⟨_, hinv t ht P hP, (hscale t P).symm⟩

/-- The Euler characteristic of level flags is that of the flags fixed by the torus of a
homogeneous basis with weights lowered by `θ σ`. -/
theorem subspaceChi_levelFlags_eq_fixed [Fintype κ] [DecidableEq κ] {D : ℕ} (μ : YoungDiagram)
    (σ θ : ℤ) (deg : ι → ZMod D) (d : ℤ → ZMod D) (a : End ℂ (ι → ℂ)) (η : Dual ℂ (ι → ℂ))
    (b : Basis κ ℂ (ι → ℂ)) (w : κ → ℤ) {d' : κ → ZMod D}
    (hb : ∀ q, b q ∈ gradePiece deg (d' q))
    (ha : ∀ q, a (b q) ∈ Submodule.span ℂ (b '' {r | w r = w q - θ * σ}))
    (hη : ∀ q, w q ≠ 0 → η (b q) = 0) :
    subspaceChi (levelFlags μ σ (fun c => gradePiece deg (d c)) a η) =
      subspaceChi {P ∈ levelFlags μ σ (fun c => gradePiece deg (d c)) a η |
        ∀ t : ℂ, t ≠ 0 → P.map (eachFactor μ.cells (scaleOp b w t)) = P} := by
  refine subspaceChi_eq_fixed_eachFactor b w (isConstructible_levelFlags deg d a η) ?_
  rintro t ht _ ⟨b', hG, ha', hη', rfl⟩
  rw [map_eachFactor_tupleSubspace]
  exact map_scaleOp_mem_levelFlags b w (fun c t v hv => scaleOp_mem_gradePiece b w hb _ t hv)
    (fun t ht => smul_scaleOp_comm b w ha ht) (fun t _ => covector_comp_scaleOp b w hη t) ht
    ⟨b', hG, ha', hη', rfl⟩

omit [Fintype ι] [DecidableEq ι] in
/-- A fixed flag gives a basis whose levels are preserved. -/
theorem exists_basis_of_fixed {μ : YoungDiagram} {σ : ℤ} {G : ℤ → Submodule ℂ (ι → ℂ)}
    {a : End ℂ (ι → ℂ)} {η : Dual ℂ (ι → ℂ)} {P : Submodule ℂ (μ.cells × ι → ℂ)}
    {b : Basis κ ℂ (ι → ℂ)} {w : κ → ℤ} (hP : P ∈ levelFlags μ σ G a η)
    (hfix : P.map (eachFactor μ.cells (scaleOp b w 2)) = P) :
    ∃ b' : Basis μ.cells ℂ (ι → ℂ),
      (∀ p : μ.cells,
        a (b' p) - goodNext μ b' p ∈ levelSpan μ σ b' (σ * (content p.1 - 1) + 1)) ∧
      (∀ p : μ.cells, 0 ≤ σ * content p.1 → η (b' p) = diagValue p.1) ∧
      (∀ q : μ.cells, (levelSpan μ σ b' (σ * content q.1)).map (scaleOp b w 2) ≤
        levelSpan μ σ b' (σ * content q.1)) ∧
      P = tupleSubspace fun q : μ.cells => levelSpan μ σ b' (σ * content q.1) := by
  obtain ⟨b', -, ha, hη, rfl⟩ := hP
  rw [map_eachFactor_tupleSubspace] at hfix
  exact ⟨b', ha, hη, fun q => (congrFun (tupleSubspace_injective hfix) q).le, rfl⟩

omit [Fintype ι] [DecidableEq ι] in
/-- The commutator of the weights with an operator lowering them by `k`. -/
theorem weightOp_comm_of_span {a : End ℂ (ι → ℂ)} (b : Basis κ ℂ (ι → ℂ))
    (w : κ → ℤ) {k : ℤ} (ha : ∀ q, a (b q) ∈ Submodule.span ℂ (b '' {r | w r = w q - k}))
    (v : ι → ℂ) : weightOp b w (a v) = a (weightOp b w v) - (k : ℂ) • a v := by
  refine LinearMap.congr_fun (b.ext fun q => ?_ :
    weightOp b w ∘ₗ a = a ∘ₗ weightOp b w - (k : ℂ) • a) v
  have hs : Submodule.span ℂ (b '' {r | w r = w q - k}) ≤
      LinearMap.ker (weightOp b w - ((w q - k : ℤ) : ℂ) • (1 : End ℂ (ι → ℂ))) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨r, hr, rfl⟩
    simp [weightOp_basis, show w r = w q - k from hr]
  have h := hs (ha q)
  simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
    sub_eq_zero] at h
  rw [LinearMap.comp_apply, h, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    weightOp_basis, map_smul, Int.cast_sub, sub_smul]

omit [Fintype ι] [DecidableEq ι] in
/-- A covector living in weight `0` kills the weight operator. -/
theorem covector_comp_weightOp {η : Dual ℂ (ι → ℂ)} (b : Basis κ ℂ (ι → ℂ))
    (w : κ → ℤ) (hη : ∀ q, w q ≠ 0 → η (b q) = 0) : η ∘ₗ weightOp b w = 0 := by
  refine b.ext fun q => ?_
  by_cases hq : w q = 0
  · simp [weightOp_basis, hq]
  · simp [weightOp_basis, hη q hq]

open scoped Classical in
/-- **The fibres of the sweep.**  The level flags of a graded nilpotent pair have Euler
characteristic one when the pair is good of the shape of the diagram in the same degrees, and
zero otherwise. -/
theorem subspaceChi_levelFlags_graded [Nonempty ι] {D : ℕ} (μ : YoungDiagram)
    (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (deg : ι → ZMod D) (e : ZMod D)
    (a : End ℂ (ι → ℂ)) (η : Dual ℂ (ι → ℂ)) (hnil : IsNilpotent a)
    (ha : ∀ r, (gradePiece deg r).map a ≤ gradePiece deg (r + e))
    (hη : ∀ r ≠ 0, gradePiece deg r ≤ LinearMap.ker η) :
    subspaceChi (levelFlags μ σ (fun c => gradePiece deg (-(c : ZMod D) * e)) a η) =
      if ∃ b, IsGoodBasis μ a η b ∧ ∀ p : μ.cells,
        b p ∈ gradePiece deg (-(content p.1 : ZMod D) * e) then 1 else 0 := by
  set G : ℤ → Submodule ℂ (ι → ℂ) := fun c => gradePiece deg (-(c : ZMod D) * e)
  -- a basis in the pattern of `ν` has the weights `σ` times the content
  have hpattern : ∀ {ν : YoungDiagram} {b : Basis ν.cells ℂ (ι → ℂ)}, IsGoodBasis ν a η b →
      (∀ q : ν.cells, a (b q) ∈ Submodule.span ℂ
        (b '' {r : ν.cells | σ * content r.1 = σ * content q.1 - 1 * σ})) ∧
      ∀ q : ν.cells, σ * content q.1 ≠ 0 → η (b q) = 0 := by
    intro ν b hb
    refine ⟨fun q => ?_, fun q hq => ?_⟩
    · rw [hb.1 q]
      unfold goodNext
      split
      · exact Submodule.subset_span ⟨_, by simp [content_nextCell, mul_sub], rfl⟩
      · exact zero_mem _
    · rw [hb.2 q, diagValue, if_neg]
      intro h
      exact hq (by simp [content, h])
  split_ifs with hgood
  · obtain ⟨b, hb, hbG⟩ := hgood
    obtain ⟨hlow, hzero⟩ := hpattern hb
    rw [subspaceChi_levelFlags_eq_fixed μ σ 1 deg _ a η b (fun q : μ.cells => σ * content q.1)
      (d' := fun q : μ.cells => -(content q.1 : ZMod D) * e) hbG hlow hzero]
    set P₀ := tupleSubspace fun q : μ.cells => levelSpan μ σ b (σ * content q.1)
    suffices hset : {P ∈ levelFlags μ σ G a η | ∀ t : ℂ, t ≠ 0 → P.map (eachFactor μ.cells
        (scaleOp b (fun q : μ.cells => σ * content q.1) t)) = P} = {P₀} by
      rw [hset, subspaceChi, image_singleton, chi_singleton]
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨⟨b, hbG, fun p => ?_, fun p _ => hb.2 p, rfl⟩,
      fun t ht => ?_⟩, fun P hP => ?_⟩
    · rw [hb.1 p, sub_self]
      exact zero_mem _
    · rw [map_eachFactor_tupleSubspace]
      refine congrArg tupleSubspace (funext fun q => ?_)
      refine le_antisymm (Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_))
        (Submodule.span_le.2 ?_)
      · rintro _ ⟨r, hr, rfl⟩
        simp only [SetLike.mem_coe, Submodule.mem_comap, scaleOp_basis]
        exact Submodule.smul_mem _ _ (mem_levelSpan_self b hr)
      · rintro _ ⟨r, hr, rfl⟩
        refine ⟨(t ^ (σ * content r.1))⁻¹ • b r,
          Submodule.smul_mem _ _ (mem_levelSpan_self b hr), ?_⟩
        simp [scaleOp_basis, smul_smul, inv_mul_cancel₀ (zpow_ne_zero _ ht)]
    · obtain ⟨b', ha', hη', hfix, rfl⟩ := exists_basis_of_fixed hP.1 (hP.2 2 two_ne_zero)
      refine congrArg tupleSubspace (funext fun q => ?_)
      exact levelSpan_eq_of_fixed hσ b _
        (fun v => by simpa using weightOp_comm_of_span b _ hlow v)
        (covector_comp_weightOp b _ hzero) ha' hη' hfix _
  · obtain ⟨ν, p, k, d, b, hl, hr⟩ := exists_normalForm deg e a η hnil ha hη
    set dd : ν.cells ⊕ (Σ i : Fin p, Fin (k i)) → ZMod D :=
      Sum.elim (fun c => -(content c.1 : ZMod D) * e) fun q => d q.1 + (q.2 : ℕ) • e
    have hdd : ∀ q, b q ∈ gradePiece deg (dd q) := by
      rintro (c | q)
      · exact (hl c).2.2
      · exact (hr q).2.2
    by_cases hs : IsEmpty (Σ i : Fin p, Fin (k i))
    · let b₀ : Basis ν.cells ℂ (ι → ℂ) := b.reindex (Equiv.sumEmpty _ _)
      have hb₀ : ∀ c, b₀ c = b (Sum.inl c) := fun c => by simp [b₀]
      have hbν : IsGoodBasis ν a η b₀ := by
        refine ⟨fun c => ?_, fun c => by rw [hb₀]; exact (hl c).2.1⟩
        rw [hb₀, (hl c).1]
        simp only [goodNext, hb₀]
      have hbG : ∀ c : ν.cells, b₀ c ∈ gradePiece deg (-(content c.1 : ZMod D) * e) := fun c => by
        rw [hb₀]
        exact (hl c).2.2
      have hne : ν ≠ μ := fun h => by
        subst h
        exact hgood ⟨b₀, hbν, hbG⟩
      obtain ⟨hlow, hzero⟩ := hpattern hbν
      rw [subspaceChi_levelFlags_eq_fixed μ σ 1 deg _ a η b₀ (fun q : ν.cells => σ * content q.1)
        hbG hlow hzero]
      refine (congrArg subspaceChi (Set.eq_empty_iff_forall_notMem.2 fun P hP => hne ?_)).trans
        (by rw [subspaceChi, image_empty, chi_empty])
      obtain ⟨b', ha', hη', hfix, -⟩ := exists_basis_of_fixed hP.1 (hP.2 2 two_ne_zero)
      have hspan : ∀ c, levelSpan μ σ b' c = levelSpan ν σ b₀ c := fun c =>
        levelSpan_eq_of_fixed hσ b₀ _ (fun v => by simpa using weightOp_comm_of_span b₀ _ hlow v)
          (covector_comp_weightOp b₀ _ hzero) ha' hη' hfix c
      have hcount : ∀ c, ((Finset.univ : Finset μ.cells).filter
          fun p => c ≤ σ * content p.1).card =
          ((Finset.univ : Finset ν.cells).filter fun p => c ≤ σ * content p.1).card := fun c => by
        rw [← finrank_levelSpan b', ← finrank_levelSpan b₀, hspan]
      refine (eq_of_card_content_eq fun c => ?_).symm
      have hsplit : ∀ (ξ : YoungDiagram),
          (ξ.cells.filter fun p => content p = c).card +
            ((Finset.univ : Finset ξ.cells).filter fun p => σ * c + 1 ≤ σ * content p.1).card =
          ((Finset.univ : Finset ξ.cells).filter fun p => σ * c ≤ σ * content p.1).card := by
        intro ξ
        rw [show (ξ.cells.filter fun p => content p = c).card =
          ((Finset.univ : Finset ξ.cells).filter fun p => content p.1 = c).card by
            rw [Finset.univ_eq_attach, Finset.filter_attach (fun p => content p = c),
              Finset.card_map, Finset.card_attach],
          ← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun p _ h h' => by
            rw [h] at h'; omega)]
        congr 1
        ext p
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hσ with rfl | rfl <;> omega
      have h1 := hsplit μ
      have h2 := hsplit ν
      have h3 := hcount (σ * c)
      have h4 := hcount (σ * c + 1)
      omega
    · obtain ⟨q₀⟩ := not_isEmpty_iff.1 hs
      set w : ν.cells ⊕ (Σ i : Fin p, Fin (k i)) → ℤ := Sum.elim (fun _ => 0) fun _ => 1
      have hlow : ∀ q, a (b q) ∈ Submodule.span ℂ (b '' {r | w r = w q - 0 * σ}) := by
        rintro (c | q)
        · rw [(hl c).1]
          unfold goodNext
          split
          · exact Submodule.subset_span ⟨_, by simp [w], rfl⟩
          · exact zero_mem _
        · rw [(hr q).1]
          split
          · exact Submodule.subset_span ⟨_, by simp [w], rfl⟩
          · exact zero_mem _
      have hzero : ∀ q, w q ≠ 0 → η (b q) = 0 := by
        rintro (c | q) hq
        · simp [w] at hq
        · exact (hr q).2.1
      rw [subspaceChi_levelFlags_eq_fixed μ σ 0 deg _ a η b w hdd hlow hzero]
      refine (congrArg subspaceChi (Set.eq_empty_iff_forall_notMem.2 fun P hP => ?_)).trans
        (by rw [subspaceChi, image_empty, chi_empty])
      obtain ⟨b', ha', hη', hfix, -⟩ := exists_basis_of_fixed hP.1 (hP.2 2 two_ne_zero)
      exact one_ne_zero (weight_eq_zero_of_fixed hσ b w
        (fun v => by simpa using weightOp_comm_of_span b w hlow v)
        (covector_comp_weightOp b w hzero) ha' hη' hfix (Sum.inr q₀))

end SkeinStructure.PlaneCurve

end
