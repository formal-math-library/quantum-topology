import Canon.Other.Proofs.Lemmas.Algebra.MaslovIndex

/-!
# Lagrangian relations and the Maslov index

A Lagrangian subspace `N` of `(V, -ω) × (W, ω')` carries Lagrangians of `V` forwards and those of
`W` backwards. The Maslov index read in the product gives the identity by which gluing decorated
bordisms with Maslov corrections is associative.
-/

noncomputable section

open Module LinearMap

namespace Canon

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- The form `-ω ⊕ ω'` on a product, whose Lagrangians are the Lagrangian relations. -/
def relationForm (ω : LinearMap.BilinForm ℝ V) (ω' : LinearMap.BilinForm ℝ W) :
    LinearMap.BilinForm ℝ (V × W) :=
  -ω.compl₁₂ (fst ℝ V W) (fst ℝ V W) + ω'.compl₁₂ (snd ℝ V W) (snd ℝ V W)

/-- The image of a subspace under a linear relation. -/
def relationImage (N : Submodule ℝ (V × W)) (L : Submodule ℝ V) : Submodule ℝ W :=
  (N ⊓ L.prod ⊤).map (snd ℝ V W)

/-- The preimage of a subspace under a linear relation. -/
def relationPreimage (N : Submodule ℝ (V × W)) (L : Submodule ℝ W) : Submodule ℝ V :=
  (N ⊓ (⊤ : Submodule ℝ V).prod L).map (fst ℝ V W)

variable {ω : LinearMap.BilinForm ℝ V} {ω' : LinearMap.BilinForm ℝ W}
  {N : Submodule ℝ (V × W)}

@[simp] theorem relationForm_apply (p q : V × W) :
    relationForm ω ω' p q = -ω p.1 q.1 + ω' p.2 q.2 := rfl

theorem mem_relationImage {L : Submodule ℝ V} {w : W} :
    w ∈ relationImage N L ↔ ∃ v ∈ L, (v, w) ∈ N := by
  constructor
  · rintro ⟨⟨v, w'⟩, ⟨hN, hv, -⟩, rfl⟩
    exact ⟨v, hv, hN⟩
  · rintro ⟨v, hv, hN⟩
    exact ⟨(v, w), ⟨hN, hv, trivial⟩, rfl⟩

theorem mem_relationPreimage {L : Submodule ℝ W} {v : V} :
    v ∈ relationPreimage N L ↔ ∃ w ∈ L, (v, w) ∈ N := by
  constructor
  · rintro ⟨⟨v', w⟩, ⟨hN, -, hw⟩, rfl⟩
    exact ⟨w, hw, hN⟩
  · rintro ⟨w, hw, hN⟩
    exact ⟨(v, w), ⟨hN, trivial, hw⟩, rfl⟩

/-- The composite of two linear relations. -/
def relationComp {U : Type*} [AddCommGroup U] [Module ℝ U] (N : Submodule ℝ (V × W))
    (N' : Submodule ℝ (W × U)) : Submodule ℝ (V × U) where
  carrier := {p | ∃ w, (p.1, w) ∈ N ∧ (w, p.2) ∈ N'}
  zero_mem' := ⟨0, N.zero_mem, N'.zero_mem⟩
  add_mem' := fun ⟨w, h, h'⟩ ⟨u, k, k'⟩ => ⟨w + u, N.add_mem h k, N'.add_mem h' k'⟩
  smul_mem' := fun c _ ⟨w, h, h'⟩ => ⟨c • w, N.smul_mem c h, N'.smul_mem c h'⟩

theorem mem_relationComp {U : Type*} [AddCommGroup U] [Module ℝ U] {N' : Submodule ℝ (W × U)}
    {p : V × U} : p ∈ relationComp N N' ↔ ∃ w, (p.1, w) ∈ N ∧ (w, p.2) ∈ N' := Iff.rfl

/-- Images along a composite are iterated images. -/
theorem relationImage_comp {U : Type*} [AddCommGroup U] [Module ℝ U]
    (N' : Submodule ℝ (W × U)) (L : Submodule ℝ V) :
    relationImage (relationComp N N') L = relationImage N' (relationImage N L) := by
  ext u
  simp only [mem_relationImage, mem_relationComp]
  constructor
  · rintro ⟨v, hv, w, h, h'⟩; exact ⟨w, ⟨v, hv, h⟩, h'⟩
  · rintro ⟨w, ⟨v, hv, h⟩, h'⟩; exact ⟨v, hv, w, h, h'⟩

/-- Preimages along a composite are iterated preimages. -/
theorem relationPreimage_comp {U : Type*} [AddCommGroup U] [Module ℝ U]
    (N' : Submodule ℝ (W × U)) (L : Submodule ℝ U) :
    relationPreimage (relationComp N N') L = relationPreimage N (relationPreimage N' L) := by
  ext v
  simp only [mem_relationPreimage, mem_relationComp]
  constructor
  · rintro ⟨u, hu, w, h, h'⟩; exact ⟨w, ⟨u, hu, h'⟩, h⟩
  · rintro ⟨w, ⟨u, hu, h'⟩, h⟩; exact ⟨u, hu, w, h, h'⟩

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The form of a relation is alternating. -/
theorem relationForm_isAlt (hω : ω.IsAlt) (hω' : ω'.IsAlt) : (relationForm ω ω').IsAlt :=
  fun p => by simp [hω _, hω' _]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The form of a relation is non-degenerate. -/
theorem relationForm_nondegenerate (hn : ω.Nondegenerate)
    (hn' : ω'.Nondegenerate) : (relationForm ω ω').Nondegenerate := by
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · refine Prod.ext (hn.1 p.1 fun v => ?_) (hn'.1 p.2 fun w => ?_)
    · simpa using hp (v, 0)
    · simpa using hp (0, w)
  · refine Prod.ext (hn.2 p.1 fun v => ?_) (hn'.2 p.2 fun w => ?_)
    · simpa using hp (v, 0)
    · simpa using hp (0, w)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- A product of Lagrangians is Lagrangian. -/
theorem IsLagrangian.prod {L : Submodule ℝ V} {L' : Submodule ℝ W} (hL : IsLagrangian ω L)
    (hL' : IsLagrangian ω' L') : IsLagrangian (relationForm ω ω') (L.prod L') := by
  ext p
  constructor
  · intro hp
    refine ⟨hL.le fun v hv => ?_, hL'.le fun w hw => ?_⟩
    · simpa using hp (v, 0) ⟨hv, L'.zero_mem⟩
    · simpa using hp (0, w) ⟨L.zero_mem, hw⟩
  · rintro ⟨h, h'⟩ q ⟨hq, hq'⟩
    simp [hL.apply_eq_zero hq h, hL'.apply_eq_zero hq' h']

/-- A Lagrangian relation carries Lagrangians to Lagrangians. -/
theorem IsLagrangian.relationImage (hω : ω.IsAlt) (hω' : ω'.IsAlt) (hn : ω.Nondegenerate)
    (hn' : ω'.Nondegenerate) (hN : IsLagrangian (relationForm ω ω') N) {L : Submodule ℝ V}
    (hL : IsLagrangian ω L) : IsLagrangian ω' (Canon.relationImage N L) := by
  have hB := relationForm_nondegenerate hn hn'
  have hr := (relationForm_isAlt hω hω').isRefl
  have hT : (relationForm ω ω').orthogonal (L.prod ⊤) = L.prod ⊥ := by
    ext p
    constructor
    · intro hp
      refine ⟨hL.le fun v hv => by simpa using hp (v, 0) ⟨hv, trivial⟩, ?_⟩
      exact hn'.2 p.2 fun w => by simpa using hp (0, w) ⟨L.zero_mem, trivial⟩
    · rintro ⟨h, (h' : p.2 = 0)⟩ q ⟨hq, -⟩
      simp [hL.apply_eq_zero hq h, h']
  ext y
  constructor
  · intro hy
    have h1 : ((0 : V), y) ∈ (relationForm ω ω').orthogonal (N ⊓ L.prod ⊤) := by
      intro q hq
      simpa using hy q.2 (mem_relationImage.2 ⟨q.1, hq.2.1, hq.1⟩)
    have h2 : (relationForm ω ω').orthogonal (N ⊓ L.prod ⊤) = N ⊔ L.prod ⊥ := by
      have e : (relationForm ω ω').orthogonal (N ⊔ L.prod ⊥) = N ⊓ L.prod ⊤ := by
        have hle : ∀ X Y, (relationForm ω ω').orthogonal (X ⊔ Y) =
            (relationForm ω ω').orthogonal X ⊓ (relationForm ω ω').orthogonal Y := fun X Y =>
          le_antisymm
            (le_inf (LinearMap.BilinForm.orthogonal_le le_sup_left)
              (LinearMap.BilinForm.orthogonal_le le_sup_right))
            fun p hp q hq => by
              obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hq
              show relationForm ω ω' (x + y) p = 0
              rw [map_add, LinearMap.add_apply,
                show relationForm ω ω' x p = 0 from hp.1 x hx,
                show relationForm ω ω' y p = 0 from hp.2 y hy, add_zero]
        rw [hle, ← hT, LinearMap.BilinForm.orthogonal_orthogonal hB hr]
        exact congrArg (· ⊓ L.prod ⊤) hN
      rw [← e, LinearMap.BilinForm.orthogonal_orthogonal hB hr]
    rw [h2, Submodule.mem_sup] at h1
    obtain ⟨⟨v, w⟩, hvw, ⟨l, w'⟩, ⟨hl, hw' : w' = 0⟩, h⟩ := h1
    simp only [Prod.mk_add_mk, Prod.mk.injEq] at h
    obtain ⟨hv, hw⟩ := h
    rw [hw', add_zero] at hw
    exact mem_relationImage.2 ⟨v, eq_neg_of_add_eq_zero_left hv ▸ L.neg_mem hl, hw ▸ hvw⟩
  · intro hy x hx
    obtain ⟨v, hv, h⟩ := mem_relationImage.1 hy
    obtain ⟨v', hv', h'⟩ := mem_relationImage.1 hx
    have := hN.apply_eq_zero h' h
    simpa [hL.apply_eq_zero hv' hv] using this

/-- In the product, the index of a relation and two products with one first factor is the index
of the image. -/
theorem maslovIndex_relation_prod_right {L : Submodule ℝ V} (hL : IsLagrangian ω L)
    (e f : Submodule ℝ W) :
    maslovIndex (relationForm ω ω') N (L.prod e) (L.prod f) =
      maslovIndex ω' (relationImage N L) e f := by
  let g : maslovSpace N (L.prod e) (L.prod f) →ₗ[ℝ] maslovSpace (relationImage N L) e f :=
    { toFun := fun p => ⟨(p.1.1.2, p.1.2.2),
        ⟨mem_relationImage.2 ⟨p.1.1.1, by
          simpa using L.sub_mem p.2.2.1 p.2.1.2.1, p.2.1.1⟩, p.2.1.2.2⟩, p.2.2.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hg : Function.Surjective g := by
    rintro ⟨⟨w, x⟩, ⟨hw, hx⟩, hs⟩
    obtain ⟨v, hv, h⟩ := mem_relationImage.1 hw
    exact ⟨⟨((v, w), (0, x)), ⟨h, L.zero_mem, hx⟩, by simpa using hv, hs⟩, rfl⟩
  have h : maslovForm (relationForm ω ω') N (L.prod e) (L.prod f) =
      (maslovForm ω' (relationImage N L) e f).comp g := QuadraticMap.ext fun p => by
    have hv : p.1.1.1 ∈ L := by simpa using L.sub_mem p.2.2.1 p.2.1.2.1
    simp [g, hL.apply_eq_zero p.2.1.2.1 hv]
  rw [maslovIndex, maslovIndex, h, QuadraticForm.sigPos_comp_of_surjective _ _ hg,
    QuadraticForm.sigNeg_comp_of_surjective _ _ hg]

/-- In the product, the index of a relation and two products with one second factor is minus the
index of the preimage. -/
theorem maslovIndex_relation_prod_left (A B : Submodule ℝ V) {e : Submodule ℝ W}
    (he : IsLagrangian ω' e) :
    maslovIndex (relationForm ω ω') N (A.prod e) (B.prod e) =
      -maslovIndex ω (relationPreimage N e) A B := by
  let g : maslovSpace N (A.prod e) (B.prod e) →ₗ[ℝ] maslovSpace (relationPreimage N e) A B :=
    { toFun := fun p => ⟨(p.1.1.1, p.1.2.1),
        ⟨mem_relationPreimage.2 ⟨p.1.1.2, by
          simpa using e.sub_mem p.2.2.2 p.2.1.2.2, p.2.1.1⟩, p.2.1.2.1⟩, p.2.2.1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hg : Function.Surjective g := by
    rintro ⟨⟨v, a⟩, ⟨hv, ha⟩, hs⟩
    obtain ⟨w, hw, h⟩ := mem_relationPreimage.1 hv
    exact ⟨⟨((v, w), (a, 0)), ⟨h, ha, e.zero_mem⟩, hs, by simpa using hw⟩, rfl⟩
  have h : maslovForm (relationForm ω ω') N (A.prod e) (B.prod e) =
      (-maslovForm ω (relationPreimage N e) A B).comp g := QuadraticMap.ext fun p => by
    have hw : p.1.1.2 ∈ e := by simpa using e.sub_mem p.2.2.2 p.2.1.2.2
    simp [g, he.apply_eq_zero p.2.1.2.2 hw]
  rw [maslovIndex, maslovIndex, h, QuadraticForm.sigPos_comp_of_surjective _ _ hg,
    QuadraticForm.sigNeg_comp_of_surjective _ _ hg, sigPos_neg, sigNeg_neg]
  ring

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The index of two products with one first factor and one product with the same second factor
as the latter vanishes. -/
theorem maslovIndex_prod_degenerate {A B : Submodule ℝ V} {e f : Submodule ℝ W}
    (hA : IsLagrangian ω A) (hB : IsLagrangian ω B) (he : IsLagrangian ω' e)
    (hf : IsLagrangian ω' f) :
    maslovIndex (relationForm ω ω') (A.prod e) (A.prod f) (B.prod f) = 0 ∧
      maslovIndex (relationForm ω ω') (A.prod e) (B.prod e) (B.prod f) = 0 := by
  have key : ∀ S T U : Submodule ℝ (V × W),
      maslovForm (relationForm ω ω') S T U = 0 → maslovIndex (relationForm ω ω') S T U = 0 :=
    fun S T U h => by
      have hneg : -maslovForm (relationForm ω ω') S T U = maslovForm (relationForm ω ω') S T U :=
        QuadraticMap.ext fun p => by simp [h]
      have := sigPos_neg (Q := maslovForm (relationForm ω ω') S T U)
      rw [hneg] at this
      rw [maslovIndex, this, sub_self]
  refine ⟨key _ _ _ (QuadraticMap.ext fun p => ?_), key _ _ _ (QuadraticMap.ext fun p => ?_)⟩
  · have hx : p.1.1.2 ∈ f := by simpa using f.sub_mem p.2.2.2 p.2.1.2.2
    simp [hA.apply_eq_zero p.2.1.2.1 p.2.1.1.1, hf.apply_eq_zero p.2.1.2.2 hx]
  · have hx : p.1.1.1 ∈ B := by simpa using B.sub_mem p.2.2.1 p.2.1.2.1
    simp [hB.apply_eq_zero p.2.1.2.1 hx, he.apply_eq_zero p.2.1.2.2 p.2.1.1.2]

/-- The identity that makes Maslov corrections associative: on the two sides of a Lagrangian
relation, correcting first at the source and then at the target agrees with the other order. -/
theorem maslovIndex_relation_assoc (hω : ω.IsAlt) (hω' : ω'.IsAlt) (hn : ω.Nondegenerate)
    (hn' : ω'.Nondegenerate) (hN : IsLagrangian (relationForm ω ω') N)
    {a b : Submodule ℝ V} {e f : Submodule ℝ W} (ha : IsLagrangian ω a) (hb : IsLagrangian ω b)
    (he : IsLagrangian ω' e) (hf : IsLagrangian ω' f) :
    maslovIndex ω a b (relationPreimage N e) + maslovIndex ω' (relationImage N a) e f =
      maslovIndex ω' (relationImage N b) e f + maslovIndex ω a b (relationPreimage N f) := by
  have hr := relationForm_isAlt hω hω'
  have hb' := relationForm_nondegenerate hn hn'
  have c₁ := maslovIndex_cocycle hr hb' hN (ha.prod he) (ha.prod hf) (hb.prod hf)
  have c₂ := maslovIndex_cocycle hr hb' hN (ha.prod he) (hb.prod he) (hb.prod hf)
  rw [maslovIndex_relation_prod_right (N := N) ha, maslovIndex_relation_prod_left (N := N) a b hf,
    (maslovIndex_prod_degenerate ha hb he hf).1] at c₁
  rw [maslovIndex_relation_prod_right (N := N) hb, maslovIndex_relation_prod_left (N := N) a b he,
    (maslovIndex_prod_degenerate ha hb he hf).2] at c₂
  rw [maslovIndex_rotate hω (relationPreimage N e) a b,
    maslovIndex_rotate hω (relationPreimage N f) a b]
  linarith

end Canon

end
