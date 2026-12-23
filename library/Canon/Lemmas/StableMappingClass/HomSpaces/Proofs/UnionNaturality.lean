/-
Naturality of classifying maps under adding a fixed part to the members.
-/
import Canon.Lemmas.StableMappingClass.Classifying.Proofs.Parametrisations
import Canon.Lemmas.StableMappingClass.Gluing.InducedHom

/-!
# Classifying maps and adding a fixed part

Let every member of a space of morphisms be enlarged by one part outside the levels of its ends,
so that a parametrisation by `S` extends along `e : S → S'` to one by `S'`, fixed off the image.
Then parametrised families extend, equivariantly along extension of diffeomorphisms by the
identity, and the classifying maps of the components commute with the induced map of mapping class
groups up to homotopy.

## Main definitions

* `StableMappingClass.HomSpaces.extendFamily`: a family of maps extended by a fixed map.
* `StableMappingClass.HomSpaces.IsAdded`: the hypotheses on the added part.

## Main results

* `StableMappingClass.HomSpaces.IsAdded.exists_componentMap`
-/

open CategoryTheory Bundle Set Filter Topology Function HigherBord CobordismProgram Opposite
open StableMappingClass.Classifying (ReferenceEmbedding Marking toInfinity toInfinity_injective
  toInfinity_padTo padTo padTo_injective homSSet IsSmoothFamily simplexPoint simplexPoint_val
  contDiff_simplexPoint continuous_simplexPoint IsDiffeoFamily diffeoFamilies)
open StableMappingClass.PositiveBoundary (slice)
open scoped Manifold ContDiff Simplicial

noncomputable section

namespace StableMappingClass.HomSpaces

section Extend

variable {S S' T V : Type*}

/-- A family of maps on `S` carried over by `e`, extended by a fixed map off the image. -/
def extendFamily (e : S → S') (g : S → T → V) (g₀ : S' → V) (p : S') (t : T) : V :=
  Function.extend e (fun q => g q t) g₀ p

/-- On the image the extension is the family. -/
theorem extendFamily_apply {e : S → S'} (he : Injective e) (g : S → T → V) (g₀ : S' → V) (q : S)
    (t : T) : extendFamily e g g₀ (e q) t = g q t :=
  he.extend_apply _ _ q

/-- Off the image the extension is the fixed map. -/
theorem extendFamily_of_notMem {e : S → S'} (g : S → T → V) (g₀ : S' → V) {p : S'}
    (hp : p ∉ range e) (t : T) : extendFamily e g g₀ p t = g₀ p :=
  extend_apply' _ _ _ hp

variable [TopologicalSpace S] [CompactSpace S] [TopologicalSpace S'] [T2Space S']
  [TopologicalSpace T]

/-- Near the image of a point near which the family is the fixed map the extension is that map. -/
theorem extendFamily_eventually_eq {e : S → S'} (he : Injective e) (hec : Continuous e)
    (g : S → T → V) {g₀ : S' → V} {b : S} {t : T}
    (h : ∀ᶠ w in 𝓝 (b, t), g w.1 w.2 = g₀ (e w.1)) :
    ∀ᶠ w in 𝓝 (e b, t), extendFamily e g g₀ w.1 w.2 = g₀ w.1 := by
  obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.1 h
  obtain ⟨U', hU', hU'o, hbU'⟩ := mem_nhds_iff.1 hU
  have hC : IsClosed (e '' U'ᶜ) := (hU'o.isClosed_compl.isCompact.image hec).isClosed
  have hb : e b ∉ e '' U'ᶜ := fun ⟨z, hz, hzb⟩ => hz (he hzb ▸ hbU')
  filter_upwards [prod_mem_nhds (hC.isOpen_compl.mem_nhds hb) hW] with w hw
  by_cases hwr : w.1 ∈ range e
  · obtain ⟨z, hz⟩ := hwr
    rw [← hz, extendFamily_apply he]
    exact hUW (show (z, w.2) ∈ U ×ˢ W from
      ⟨hU' (by_contra fun hzU => hw.1 ⟨z, hzU, hz⟩), hw.2⟩)
  · exact extendFamily_of_notMem g g₀ hwr w.2

/-- Away from the image the extension is the fixed map. -/
theorem extendFamily_eventually_eq_of_notMem {e : S → S'} (hec : Continuous e) (g : S → T → V)
    (g₀ : S' → V) {p : S'} (hp : p ∉ range e) (t : T) :
    ∀ᶠ w in 𝓝 (p, t), extendFamily e g g₀ w.1 w.2 = g₀ w.1 := by
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
    ((isCompact_range hec).isClosed.isOpen_compl.mem_nhds hp)] with w hw
  exact extendFamily_of_notMem g g₀ hw w.2

end Extend

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {A B A' B' : CobObj F E 2 0}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S]
  {S' : Type} [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S']
  [IsManifold (𝓡∂ 2) ∞ S'] [T2Space S'] [CompactSpace S']
  {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡∂ 2) S'}

section Smooth

omit [CompactSpace S']

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {e : S → S'}
  (hec : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ e) (hei : Injective e)
  (hed : ∀ q, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) e q))
  {l : ℕ} {k : S → ExtSimplex l → V} {q₀ : S' → V}

include hec hei hed

omit [T2Space S] in
/-- The extension of a smooth family that is the fixed map near the boundary is smooth. -/
theorem contMDiff_extendFamily
    (hks : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, Fin (l + 1) → ℝ)) 𝓘(ℝ, V) ∞
      fun w : S × (Fin (l + 1) → ℝ) => k w.1 (simplexPoint w.2))
    (hq₀ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, V) ∞ q₀)
    (hnear : ∀ b ∈ (𝓡∂ 2).boundary S, ∀ s, ∀ᶠ w in 𝓝 (b, s), k w.1 w.2 = q₀ (e w.1)) :
    ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, Fin (l + 1) → ℝ)) 𝓘(ℝ, V) ∞
      fun w : S' × (Fin (l + 1) → ℝ) => extendFamily e k q₀ w.1 (simplexPoint w.2) := by
  have hc : Continuous fun w : S' × (Fin (l + 1) → ℝ) => (w.1, simplexPoint w.2) :=
    continuous_fst.prodMk (continuous_simplexPoint.comp continuous_snd)
  rintro ⟨p, u⟩
  by_cases hp : p ∈ range e
  · obtain ⟨q, rfl⟩ := hp
    by_cases hq : q ∈ (𝓡∂ 2).boundary S
    · refine ((hq₀ (e q)).comp (e q, u) contMDiffAt_fst).congr_of_eventuallyEq ?_
      filter_upwards [(hc.continuousAt (x := (e q, u))).eventually
        (extendFamily_eventually_eq hei hec.continuous k
          (hnear q hq (simplexPoint u)))] with w hw
      exact hw
    · rw [← (𝓡∂ 2).compl_interior, notMem_compl_iff] at hq
      have hloc := isLocalDiffeomorphAt_of_interior hec hed hq
      have h1 : ContMDiffAt ((𝓡∂ 2).prod 𝓘(ℝ, Fin (l + 1) → ℝ))
          ((𝓡∂ 2).prod 𝓘(ℝ, Fin (l + 1) → ℝ)) ∞
          (fun w : S' × (Fin (l + 1) → ℝ) => (hloc.localInverse w.1, w.2)) (e q, u) :=
        (hloc.localInverse_contMDiffAt.comp (e q, u) contMDiffAt_fst).prodMk contMDiffAt_snd
      refine ((hks _).comp (e q, u) h1).congr_of_eventuallyEq ?_
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
        (hloc.localInverse.open_source.mem_nhds hloc.localInverse_mem_source)] with w hw
      conv_lhs => rw [← hloc.localInverse_right_inv hw]
      rw [extendFamily_apply hei]
      rfl
  · refine ((hq₀ p).comp (p, u) contMDiffAt_fst).congr_of_eventuallyEq ?_
    filter_upwards [(hc.continuousAt (x := (p, u))).eventually
      (extendFamily_eventually_eq_of_notMem hec.continuous k q₀ hp
        (simplexPoint u))] with w hw
    exact hw

omit [T2Space S] in
/-- The extension of a family of immersions that is the fixed immersion near the boundary is a
family of immersions. -/
theorem injective_mfderiv_extendFamily {s : ExtSimplex l}
    (hkd : ∀ q, MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, V) (fun q => k q s) q)
    (hki : ∀ q, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, V) (fun q => k q s) q))
    (hq₀i : ∀ p, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, V) q₀ p))
    (hnear : ∀ b ∈ (𝓡∂ 2).boundary S, ∀ s, ∀ᶠ w in 𝓝 (b, s), k w.1 w.2 = q₀ (e w.1)) (p : S') :
    Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, V) (fun p => extendFamily e k q₀ p s) p) := by
  have hsl : ∀ {p : S'}, (∀ᶠ w in 𝓝 (p, s), extendFamily e k q₀ w.1 w.2 = q₀ w.1) →
      (fun p => extendFamily e k q₀ p s) =ᶠ[𝓝 p] q₀ := fun {p} hw =>
    (((continuous_id (X := S')).prodMk (continuous_const (y := s))).continuousAt
      (x := p)).eventually hw
  by_cases hp : p ∈ range e
  · obtain ⟨q, rfl⟩ := hp
    by_cases hq : q ∈ (𝓡∂ 2).boundary S
    · rw [(hsl (extendFamily_eventually_eq hei hec.continuous k
        (hnear q hq s))).mfderiv_eq]
      exact hq₀i _
    · rw [← (𝓡∂ 2).compl_interior, notMem_compl_iff] at hq
      have hloc := isLocalDiffeomorphAt_of_interior hec hed hq
      have hinv : hloc.localInverse (e q) = q :=
        hloc.localInverse_left_inv hloc.localInverse_mem_target
      rw [(Filter.EventuallyEq.mfderiv_eq (f₁ := fun p => extendFamily e k q₀ p s)
        (f := (fun q => k q s) ∘ hloc.localInverse) (by
          filter_upwards [hloc.localInverse.open_source.mem_nhds hloc.localInverse_mem_source]
            with w hw
          conv_lhs => rw [← hloc.localInverse_right_inv hw]
          exact extendFamily_apply hei k q₀ _ s)),
        mfderiv_comp (e q) (by rw [hinv]; exact hkd q)
          (hloc.localInverse_mdifferentiableAt (by simp))]
      rw [hinv]
      refine (hki q).comp ?_
      intro u₁ u₂ hu
      have hcomp := mfderiv_comp (I := 𝓡∂ 2) (I' := 𝓡∂ 2) (I'' := 𝓡∂ 2) q
        (hloc.localInverse_mdifferentiableAt (by simp))
        ((hec q).mdifferentiableAt (by simp))
      rw [hloc.localInverse_eventuallyEq_left.mfderiv_eq, mfderiv_id] at hcomp
      obtain ⟨w₁, rfl⟩ := (hed q).2 u₁
      obtain ⟨w₂, rfl⟩ := (hed q).2 u₂
      exact congrArg _ ((DFunLike.congr_fun hcomp w₁).trans
        (hu.trans (DFunLike.congr_fun hcomp w₂).symm))
  · rw [(hsl (extendFamily_eventually_eq_of_notMem hec.continuous k q₀ hp s)).mfderiv_eq]
    exact hq₀i _

end Smooth

/-- The members of one space are enlarged by a fixed part to members of the other, compatibly
with an embedding of the surfaces. -/
structure IsAdded (K : Marking A B S) (K' : Marking A' B' S') (o : Manifold.Orientation (𝓡∂ 2) S)
    (o' : Manifold.Orientation (𝓡∂ 2) S') (e : S → S') (v : homSSet A B ⟶ homSSet A' B')
    (R : Set ((ℕ → ℝ) × ℝ)) : Prop where
  /-- The embedding is smooth. -/
  contMDiff : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ e
  /-- The embedding is injective. -/
  injective : Injective e
  /-- The embedding preserves the orientations. -/
  preserves : o.Preserves o' e
  /-- The parametrisations agree. -/
  emb_eq : ∀ p, toInfinity (K'.emb.toFun (e p)) = toInfinity (K.emb.toFun p)
  /-- The added part is outside the levels. -/
  notMem_Ioo : ∀ y ∈ R, y.2 ∉ Ioo K.emb.lower K.emb.upper
  /-- The added part is in the larger member. -/
  subset_range : R ⊆ range fun p => toInfinity (K'.emb.toFun p)
  /-- The rest of the larger member is in the added part. -/
  mem_of_notMem : ∀ p ∉ range e, toInfinity (K'.emb.toFun p) ∈ R
  /-- The lower level does not go up. -/
  lower_le : K'.emb.lower ≤ K.emb.lower
  /-- The upper level does not go down. -/
  le_upper : K.emb.upper ≤ K'.emb.upper
  /-- The members are enlarged by the part. -/
  slice_eq : ∀ (D : SimplexCategoryᵒᵖ) (G : (homSSet A B).obj D) s,
    slice (v.app D G).1 s = R ∪ slice G.1 s

namespace IsAdded

variable {K : Marking A B S} {K' : Marking A' B' S'} {e : S → S'}
  {v : homSSet A B ⟶ homSSet A' B'} {R : Set ((ℕ → ℝ) × ℝ)} (h : IsAdded K K' o o' e v R)
  {l : ℕ}

include h

omit [T2Space S] [CompactSpace S] [T2Space S'] [CompactSpace S'] in
/-- The extension of a family of embeddings is injective at each parameter. -/
theorem injective_extend {φ : S → ExtSimplex l → (ℕ → ℝ) × ℝ}
    (hφ : K.emb.IsEmbeddingFamily l φ) (s : ExtSimplex l) :
    Function.Injective fun p => extendFamily e φ (fun p => toInfinity (K'.emb.toFun p)) p s := by
  have key : ∀ q : S, ∀ p' ∉ range e, φ q s ≠ toInfinity (K'.emb.toFun p') := by
    intro q p' hp' hpp
    have hR := h.notMem_Ioo _ (h.mem_of_notMem _ hp')
    rw [← hpp] at hR
    have hq : q ∈ (𝓡∂ 2).boundary S := by_contra fun hq => hR (hφ.mem_Ioo q hq s)
    rw [show φ q s = toInfinity (K.emb.toFun q) from (hφ.near q hq s).self_of_nhds,
      ← h.emb_eq] at hpp
    exact hp' ⟨q, K'.emb.injective (toInfinity_injective hpp)⟩
  intro p p' hpp
  by_cases hp : p ∈ range e <;> by_cases hp' : p' ∈ range e
  · obtain ⟨q, rfl⟩ := hp
    obtain ⟨q', rfl⟩ := hp'
    simp only [extendFamily_apply h.injective] at hpp
    rw [hφ.injective s hpp]
  · obtain ⟨q, rfl⟩ := hp
    simp only [extendFamily_apply h.injective, extendFamily_of_notMem _ _ hp'] at hpp
    exact absurd hpp (key q p' hp')
  · obtain ⟨q', rfl⟩ := hp'
    simp only [extendFamily_apply h.injective, extendFamily_of_notMem _ _ hp] at hpp
    exact absurd hpp.symm (key q' p hp)
  · simp only [extendFamily_of_notMem _ _ hp, extendFamily_of_notMem _ _ hp'] at hpp
    exact K'.emb.injective (toInfinity_injective hpp)

omit [T2Space S] [CompactSpace S'] in
/-- The extension of a family of embeddings is one. -/
theorem isEmbeddingFamily_extend {φ : S → ExtSimplex l → (ℕ → ℝ) × ℝ}
    (hφ : K.emb.IsEmbeddingFamily l φ) :
    K'.emb.IsEmbeddingFamily l
      (extendFamily e φ fun p => toInfinity (K'.emb.toFun p)) := by
  have hed := bijective_mfderiv_of_preserves h.preserves
  obtain ⟨n, g, ⟨G, hG, hGg⟩, hφg, hgi⟩ := hφ.exists_model
  set N := n + K'.emb.dim
  have hn : n ≤ N := Nat.le_add_right _ _
  have hN : K'.emb.dim ≤ N := Nat.le_add_left _ _
  set q₀ : S' → (Fin N → ℝ) × ℝ := fun p => padTo K'.emb.dim N (K'.emb.toFun p)
  set k : S → ExtSimplex l → (Fin N → ℝ) × ℝ := fun q s => padTo n N (g q s)
  have hq₀ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, (Fin N → ℝ) × ℝ) ∞ q₀ :=
    (padTo K'.emb.dim N).contMDiff.comp K'.emb.contMDiff
  have hk : ∀ q s, toInfinity (k q s) = φ q s := fun q s =>
    (toInfinity_padTo hn _).trans (hφg q s).symm
  have hq₀v : ∀ p, toInfinity (q₀ p) = toInfinity (K'.emb.toFun p) := fun p => toInfinity_padTo hN _
  have hnear : ∀ b ∈ (𝓡∂ 2).boundary S, ∀ s, ∀ᶠ w in 𝓝 (b, s), k w.1 w.2 = q₀ (e w.1) :=
    fun b hb s => (hφ.near b hb s).mono fun w hw => toInfinity_injective
      (by rw [hk, hw, hq₀v, h.emb_eq])
  refine ⟨⟨N, extendFamily e k q₀, ⟨fun w => extendFamily e k q₀ w.1 (simplexPoint w.2), ?_,
    fun p s => by simp only [simplexPoint_val]⟩, fun p s => ?_, fun s p => ?_⟩, fun s => ?_,
    fun b hb s => ?_, fun p hp s => ?_⟩
  · exact contMDiff_extendFamily h.contMDiff h.injective hed (((padTo n N).contMDiff.comp
      (hG.comp (contMDiff_fst.prodMk (contDiff_simplexPoint.contMDiff.comp contMDiff_snd)))).congr
        fun w => by simp only [k, comp_apply, hGg]) hq₀ hnear
  · by_cases hp : p ∈ range e
    · obtain ⟨q, rfl⟩ := hp
      rw [extendFamily_apply h.injective, extendFamily_apply h.injective, hk]
    · rw [extendFamily_of_notMem _ _ hp, extendFamily_of_notMem _ _ hp, hq₀v]
  · -- immersion
    have hgs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, (Fin n → ℝ) × ℝ) ∞ fun q => g q s :=
      (hG.comp (contMDiff_id.prodMk contMDiff_const)).congr fun q => (hGg q s).symm
    have hkd := fun q => (padTo n N).hasMFDerivAt.comp q
      ((hgs q).mdifferentiableAt (by simp)).hasMFDerivAt
    refine injective_mfderiv_extendFamily h.contMDiff h.injective hed
      (fun q => (hkd q).mdifferentiableAt)
      (fun q => (hkd q).mfderiv ▸ (padTo_injective hn).comp (hgi s q)) (fun p => ?_) hnear p
    show Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin N → ℝ) × ℝ)
      (padTo K'.emb.dim N ∘ K'.emb.toFun) p)
    rw [((padTo K'.emb.dim N).hasMFDerivAt.comp p
      ((K'.emb.contMDiff p).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv]
    exact (padTo_injective hN).comp (K'.emb.immersion p)
  · exact h.injective_extend hφ s
  · by_cases hbr : b ∈ range e
    · obtain ⟨q, rfl⟩ := hbr
      by_cases hq : q ∈ (𝓡∂ 2).boundary S
      · exact extendFamily_eventually_eq h.injective h.contMDiff.continuous φ
          ((hφ.near q hq s).mono fun w hw => hw.trans (h.emb_eq _).symm)
      · rw [← (𝓡∂ 2).compl_interior, notMem_compl_iff] at hq
        rw [← (𝓡∂ 2).compl_interior] at hb
        exact absurd (Manifold.isInteriorPoint_of_continuous_injective h.contMDiff.continuous
          h.injective hq) hb
    · exact extendFamily_eventually_eq_of_notMem h.contMDiff.continuous φ _ hbr s
  · by_cases hpr : p ∈ range e
    · obtain ⟨q, rfl⟩ := hpr
      rw [extendFamily_apply h.injective]
      by_cases hq : q ∈ (𝓡∂ 2).boundary S
      · rw [show φ q s = toInfinity (K.emb.toFun q) from (hφ.near q hq s).self_of_nhds,
          ← h.emb_eq]
        exact K'.emb.mem_Ioo _ hp
      · exact ⟨h.lower_le.trans_lt (hφ.mem_Ioo q hq s).1,
          (hφ.mem_Ioo q hq s).2.trans_le h.le_upper⟩
    · rw [extendFamily_of_notMem _ _ hpr]
      exact K'.emb.mem_Ioo _ hp

omit [T2Space S] [CompactSpace S'] in
/-- The extension of a parametrised family parametrises the enlarged member. -/
theorem isParametrised_extend {D : SimplexCategoryᵒᵖ} (x : K.paramSSet.obj D) :
    K'.IsParametrised D.unop.len
      (extendFamily e x.1.1 fun p => toInfinity (K'.emb.toFun p),
        (v.app D ⟨x.1.2, x.2.2.1⟩).1) := by
  refine ⟨h.isEmbeddingFamily_extend x.2.1, (v.app D _).2, fun s => ?_⟩
  refine (h.slice_eq D _ s).trans (Set.ext fun y => ?_)
  rw [show slice x.1.2 s = range fun q => x.1.1 q s from x.2.2.2 s]
  dsimp only
  constructor
  · rintro (hy | ⟨q, rfl⟩)
    · obtain ⟨p, rfl⟩ := h.subset_range hy
      refine ⟨p, ?_⟩
      by_cases hp : p ∈ range e
      · obtain ⟨q, rfl⟩ := hp
        have hy' := h.notMem_Ioo _ hy
        simp only [h.emb_eq] at hy'
        have hq : q ∈ (𝓡∂ 2).boundary S := by_contra fun hq => hy' (K.emb.mem_Ioo q hq)
        simp only [extendFamily_apply h.injective, h.emb_eq]
        exact (x.2.1.near q hq s).self_of_nhds
      · exact extendFamily_of_notMem _ _ hp s
    · exact ⟨e q, extendFamily_apply h.injective _ _ q s⟩
  · rintro ⟨p, rfl⟩
    by_cases hp : p ∈ range e
    · obtain ⟨q, rfl⟩ := hp
      exact Or.inr ⟨q, (extendFamily_apply h.injective _ _ q s).symm⟩
    · refine Or.inl ?_
      simp only [extendFamily_of_notMem _ _ hp]
      exact h.mem_of_notMem p hp

omit [T2Space S] [CompactSpace S'] in
/-- The map of parametrised members that extends them. -/
theorem exists_paramMap : ∃ u : K.paramSSet ⟶ K'.paramSSet, u ≫ K'.paramForget =
    K.paramForget ≫ v ∧ ∀ D x, (u.app D x).1.1 =
      extendFamily e x.1.1 fun p => toInfinity (K'.emb.toFun p) := by
  refine ⟨{
    app := fun D => ↾fun x => ⟨_, h.isParametrised_extend x⟩
    naturality := fun D D' θ => ConcreteCategory.hom_ext _ _ fun x =>
      Subtype.ext (Prod.ext (funext fun p => funext fun s => ?_) ?_) },
    NatTrans.ext (funext fun D => ConcreteCategory.hom_ext _ _ fun x => rfl), fun D x => rfl⟩
  · rfl
  · exact congrArg Subtype.val (NatTrans.naturality_apply v θ ⟨x.1.2, x.2.2.1⟩)

/-- The extension of a family of diffeomorphisms is one. -/
theorem exists_extendDiffeo (f : diffeoFamilies o l) :
    ∃ f' : diffeoFamilies o' l, ∀ s, ((f'.1 s : nearFixing o') : S' ≃ₜ S') =
      (extendHom h.contMDiff h.injective (bijective_mfderiv_of_preserves h.preserves) h.preserves
        (f.1 s) : S' ≃ₜ S') := by
  have hed := bijective_mfderiv_of_preserves h.preserves
  have hn : ∀ b ∈ (𝓡∂ 2).boundary S', ∀ s, ∀ᶠ w in 𝓝 (b, s),
      extendFamily e (fun q s => e ((f.1 s : S ≃ₜ S) q)) id w.1 w.2 = w.1 := by
    intro b hb s
    by_cases hbr : b ∈ range e
    · obtain ⟨q, rfl⟩ := hbr
      have hq : q ∈ (𝓡∂ 2).boundary S := by
        by_contra hq
        rw [← (𝓡∂ 2).compl_interior, notMem_compl_iff] at hq
        rw [← (𝓡∂ 2).compl_interior] at hb
        exact hb (Manifold.isInteriorPoint_of_continuous_injective h.contMDiff.continuous
          h.injective hq)
      exact extendFamily_eventually_eq (g₀ := id) h.injective h.contMDiff.continuous _
        ((f.2.near q hq s).mono fun w hw => congrArg e hw)
    · exact extendFamily_eventually_eq_of_notMem h.contMDiff.continuous _ id hbr s
  have hmem : ∀ s, (extendHom h.contMDiff h.injective hed h.preserves (f.1 s) : S' ≃ₜ S') ∈
      nearFixing o' := fun s => ⟨(extendHom h.contMDiff h.injective hed h.preserves (f.1 s)).2,
    fun b hb => (((continuous_id (X := S')).prodMk (continuous_const (y := s))).continuousAt
      (x := b)).eventually (hn b hb s)⟩
  refine ⟨⟨fun s => ⟨_, hmem s⟩, ⟨?_, fun b hb s => hn b hb s⟩⟩, fun s => rfl⟩
  have hc : Continuous fun w : S × (Fin (l + 1) → ℝ) => (w.1, simplexPoint w.2) :=
    continuous_fst.prodMk (continuous_simplexPoint.comp continuous_snd)
  rintro ⟨p, u⟩
  by_cases hp : p ∈ range e
  · obtain ⟨q, rfl⟩ := hp
    by_cases hq : q ∈ (𝓡∂ 2).boundary S
    · refine contMDiffAt_fst.congr_of_eventuallyEq ?_
      filter_upwards [(((continuous_fst.prodMk (continuous_simplexPoint.comp continuous_snd) :
        Continuous fun w : S' × (Fin (l + 1) → ℝ) => (w.1, simplexPoint w.2))).continuousAt
          (x := (e q, u))).eventually (extendFamily_eventually_eq (g₀ := id) h.injective
            h.contMDiff.continuous (fun q s => e ((f.1 s : S ≃ₜ S) q))
            ((f.2.near q hq (simplexPoint u)).mono fun w hw => congrArg e hw))] with w hw
      exact hw
    · rw [← (𝓡∂ 2).compl_interior, notMem_compl_iff] at hq
      have hloc := isLocalDiffeomorphAt_of_interior h.contMDiff hed hq
      refine (((h.contMDiff _).comp _ (f.2.contMDiff _)).comp (e q, u)
        ((hloc.localInverse_contMDiffAt.comp (e q, u) contMDiffAt_fst).prodMk
          contMDiffAt_snd)).congr_of_eventuallyEq ?_
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
        (hloc.localInverse.open_source.mem_nhds hloc.localInverse_mem_source)] with w hw
      conv_lhs => rw [← hloc.localInverse_right_inv hw]
      exact extendFamily_apply h.injective (fun q s => e ((f.1 s : S ≃ₜ S) q)) id _ _
  · refine contMDiffAt_fst.congr_of_eventuallyEq ?_
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      ((isCompact_range h.contMDiff.continuous).isClosed.isOpen_compl.mem_nhds hp)] with w hw
    exact extendMap_of_notMem e _ hw

/-- **Classifying maps commute with adding the part up to homotopy.** -/
theorem exists_componentMap [PreconnectedSpace S] [PreconnectedSpace S']
    (hb : ((𝓡∂ 2).boundary S).Nonempty) (hb' : ((𝓡∂ 2).boundary S').Nonempty)
    {φ : Surface.Mod o (∅ : Set S) →* Surface.Mod o' (∅ : Set S')}
    (hφ : ∀ k : nearFixing o, φ (QuotientGroup.mk ⟨k, nearFixing_le k.2⟩) =
      QuotientGroup.mk (extendHom h.contMDiff h.injective
        (bijective_mfderiv_of_preserves h.preserves) h.preserves k)) :
    ∃ vc : (K.paramComponent : SSet.{0}) ⟶ K'.paramComponent, vc ≫ K'.paramComponent.ι = K.paramComponent.ι ≫ v ∧
      ∀ {f : (K.paramComponent : SSet.{0}) ⟶ Classifying.barSSet (Surface.Mod o (∅ : Set S))},
        (K.simplicialAction o hb).freeQuotient.IsClassifying f →
      ∀ {f' : (K'.paramComponent : SSet.{0}) ⟶ Classifying.barSSet (Surface.Mod o' (∅ : Set S'))},
        (K'.simplicialAction o' hb').freeQuotient.IsClassifying f' →
        Nonempty (SSet.Homotopy (f ≫ Classifying.barMap φ) (vc ≫ f')) := by
  obtain ⟨u, hu, hux⟩ := h.exists_paramMap
  have hmem : ∀ D (y : (K.paramComponent : SSet.{0}).obj D), v.app D y.1 ∈ K'.paramComponent.obj D := by
    rintro D ⟨_, x, rfl⟩
    exact ⟨u.app D x, ConcreteCategory.congr_hom (NatTrans.congr_app hu D) x⟩
  let vc : (K.paramComponent : SSet.{0}) ⟶ K'.paramComponent :=
    { app := fun D => ↾fun y => ⟨v.app D y.1, hmem D y⟩
      naturality := fun D D' θ => ConcreteCategory.hom_ext _ _ fun y =>
        Subtype.ext (NatTrans.naturality_apply v θ y.1) }
  refine ⟨vc, rfl, fun {f} hf {f'} hf' => ?_⟩
  choose σ hσ using fun (D : SimplexCategoryᵒᵖ) (f : diffeoFamilies o D.unop.len) =>
    h.exists_extendDiffeo f
  refine (K.simplicialAction o hb).nonempty_homotopy_natural (K'.simplicialAction o' hb') φ σ
    (fun D g => ?_) u vc ?_ (fun D g x => ?_) hf hf'
  · refine Eq.trans ?_ (hφ (g.1 (ExtSimplex.vertex 0))).symm
    exact congrArg QuotientGroup.mk (Subtype.ext (hσ D g (ExtSimplex.vertex 0)))
  · exact NatTrans.ext (funext fun D => ConcreteCategory.hom_ext _ _ fun x =>
      Subtype.ext (ConcreteCategory.congr_hom (NatTrans.congr_app hu D) x).symm)
  · let g₀ : diffeoFamilies o D.unop.len := g
    refine Subtype.ext (Prod.ext (funext fun p => funext fun s => ?_) ?_)
    · show (u.app D _).1.1 p s = (u.app D x).1.1 ((((σ D g₀)⁻¹).1 s : S' ≃ₜ S') p) s
      rw [hux, hux]
      have hinv : (((σ D g₀)⁻¹).1 s : S' ≃ₜ S') p = extendMap e ((g₀⁻¹).1 s : S ≃ₜ S) p := by
        show (((σ D g₀).1 s : nearFixing o') : S' ≃ₜ S').symm p = _
        rw [hσ D g₀ s]
        rfl
      rw [hinv]
      by_cases hp : p ∈ range e
      · obtain ⟨q, rfl⟩ := hp
        rw [extendFamily_apply h.injective, extendMap_apply h.injective,
          extendFamily_apply h.injective]
        rfl
      · rw [extendFamily_of_notMem _ _ hp, extendMap_of_notMem e _ hp,
          extendFamily_of_notMem _ _ hp]
    · exact congrArg Subtype.val
        ((ConcreteCategory.congr_hom (NatTrans.congr_app hu D)
          ((K.simplicialAction o hb).act D g x)).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app hu D) x).symm)

end IsAdded

end StableMappingClass.HomSpaces
