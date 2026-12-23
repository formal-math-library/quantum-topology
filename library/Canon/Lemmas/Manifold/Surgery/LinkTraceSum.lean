/-
The disjoint union of the traces of two framed links is the trace of their union.
-/
import Canon.Bordism.Monoidal
import Canon.Lemmas.Bordism.EndsBoundary
import Canon.Manifold.SurgeryTrace.Link

/-!
# Disjoint unions of traces

## Main results

* `Manifold.FramedSphere.Embedding.inl`, `Manifold.FramedSphere.Embedding.inr`: a framed sphere of
  a summand as one of the disjoint union.
* `Manifold.FramedSphere.isLinkTrace_sum`: the disjoint union of two traces is the trace of the
  union of the two families.
-/

open scoped Manifold ContDiff
open Module Metric Set

noncomputable section

namespace Manifold.FramedSphere

variable {n k m r r' : ℕ}

section Embedding

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M']
  [IsManifold (𝓡 n) ∞ M'] [T2Space M']
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N']
  {o : Orientation (𝓡 n) M} {o' : Orientation (𝓡 n) M'}

/-- A framed sphere of the left summand as one of the disjoint union. -/
def Embedding.inl (S : Embedding o k m) (o' : Orientation (𝓡 n) M') :
    Embedding (o.sum o') k m where
  toFun p := Sum.inl (S.toFun p)
  injective' := Sum.inl_injective.comp S.injective'
  exists_extension' := by
    obtain ⟨F, hF, h₁, h₂⟩ := S.exists_extension'
    refine ⟨Sum.inl ∘ F, ContMDiff.inl.comp hF, fun p => congrArg Sum.inl (h₁ p), fun p => ?_⟩
    rw [Orientation.neg_sum]
    exact (Orientation.preservesAt_inl_comp_iff _ _ _ _ _).2 (h₂ p)

/-- A framed sphere of the right summand as one of the disjoint union. -/
def Embedding.inr (S : Embedding o' k m) (o : Orientation (𝓡 n) M) :
    Embedding (o.sum o') k m where
  toFun p := Sum.inr (S.toFun p)
  injective' := Sum.inr_injective.comp S.injective'
  exists_extension' := by
    obtain ⟨F, hF, h₁, h₂⟩ := S.exists_extension'
    refine ⟨Sum.inr ∘ F, ContMDiff.inr.comp hF, fun p => congrArg Sum.inr (h₁ p), fun p => ?_⟩
    rw [Orientation.neg_sum]
    exact (Orientation.preservesAt_inr_comp_iff _ _ _ _ _).2 (h₂ p)

/-- A belt sphere in the left summand. -/
theorem Embedding.IsBeltSphere.inl {S : Embedding o k m} {i : N → M} {B : Set N}
    (h : S.IsBeltSphere i B) (o' : Orientation (𝓡 n) M') (i' : N' → M') :
    (S.inl o').IsBeltSphere (Sum.map i i') (Sum.inl '' B) := by
  cases m with
  | zero =>
    obtain rfl : B = ∅ := h
    exact image_empty _
  | succ m =>
    obtain ⟨g, h₁, h₂, h₃, rfl, h₄⟩ := h
    refine ⟨Sum.inl ∘ g, Sum.inl_injective.comp_injOn h₁, ContMDiff.inl.comp_contMDiffOn h₂,
      fun q hq => ?_, (image_comp _ _ _).symm, fun u v w θ hθ hw => congrArg Sum.inl
        (h₄ u v w θ hθ hw)⟩
    rw [show mfderiv ((𝓡 (k + 1)).prod (𝓡 m)) (𝓡 n) (Sum.inl ∘ g : _ → N ⊕ N') q = _ from
      mfderiv_inl_comp g q]
    exact h₃ q hq

/-- A belt sphere in the right summand. -/
theorem Embedding.IsBeltSphere.inr {S : Embedding o' k m} {i' : N' → M'} {B : Set N'}
    (h : S.IsBeltSphere i' B) (o : Orientation (𝓡 n) M) (i : N → M) :
    (S.inr o).IsBeltSphere (Sum.map i i') (Sum.inr '' B) := by
  cases m with
  | zero =>
    obtain rfl : B = ∅ := h
    exact image_empty _
  | succ m =>
    obtain ⟨g, h₁, h₂, h₃, rfl, h₄⟩ := h
    refine ⟨Sum.inr ∘ g, Sum.inr_injective.comp_injOn h₁, ContMDiff.inr.comp_contMDiffOn h₂,
      fun q hq => ?_, (image_comp _ _ _).symm, fun u v w θ hθ hw => congrArg Sum.inr
        (h₄ u v w θ hθ hw)⟩
    rw [show mfderiv ((𝓡 (k + 1)).prod (𝓡 m)) (𝓡 n) (Sum.inr ∘ g : _ → N ⊕ N') q = _ from
      mfderiv_inr_comp g q]
    exact h₃ q hq

end Embedding

section Cylinder

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {P : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin n)) P]
  {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (n + 1)) X]

/-- A map of the cylinder over `P` that is, near a point over the image of a summand `M` of `P`, a
map of the cylinder over `M` followed by an immersion, is smooth with injective differential there
when the latter is. -/
theorem contMDiffAt_cylinder_of_retraction {e : M → P} {ρ : P → M} {f : W → X}
    {c : M × unitInterval → W} {C : P × unitInterval → X} {x : M} {t : unitInterval}
    (he : ContMDiff (𝓡 n) (𝓡 n) ∞ e) (hρ : ContMDiff (𝓡 n) (𝓡 n) ∞ ρ) (hρe : ∀ x, ρ (e x) = x)
    (hf : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f)
    (hf' : ∀ w, Function.Injective (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f w))
    (hC : C =ᶠ[nhds (e x, t)] f ∘ c ∘ Prod.map ρ id)
    (hc : ContMDiffAt ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) ∞ c (x, t) ∧
      Function.Injective (mfderiv ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) c (x, t))) :
    ContMDiffAt ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) ∞ C (e x, t) ∧
      Function.Injective (mfderiv ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) C (e x, t)) := by
  have hP : ContMDiff ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞
      (Prod.map ρ (id : unitInterval → unitInterval)) := hρ.prodMap contMDiff_id
  have hx : Prod.map ρ (id : unitInterval → unitInterval) (e x, t) = (x, t) :=
    Prod.ext (hρe x) rfl
  have hc' : ContMDiffAt ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) ∞ c (Prod.map ρ id (e x, t)) :=
    hx ▸ hc.1
  refine ⟨(hf.contMDiffAt.comp _ (hc'.comp _ hP.contMDiffAt)).congr_of_eventuallyEq hC, ?_⟩
  let D : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) →L[ℝ]
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) :=
    mfderiv ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1))
      (Prod.map ρ (id : unitInterval → unitInterval)) (e x, t)
  have hD : Function.Surjective D := fun v => by
    have hι : ContMDiff ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞
        (Prod.map e id : M × unitInterval → P × unitInterval) := he.prodMap contMDiff_id
    have h := mfderiv_comp (I'' := (𝓡 n).prod (𝓡∂ 1)) (x, t)
      (hP.mdifferentiableAt (x := (e x, t)) (by simp)) (hι.mdifferentiableAt (by simp))
    rw [show Prod.map ρ id ∘ Prod.map e id = (id : M × unitInterval → _) from
      funext fun p => Prod.ext (hρe p.1) rfl, mfderiv_id] at h
    exact ⟨_, (DFunLike.congr_fun h v).symm⟩
  have hD' : Function.Injective D :=
    LinearMap.injective_iff_surjective.2 (show Function.Surjective D.toLinearMap from hD)
  rw [hC.mfderiv_eq, mfderiv_comp _ (hf.mdifferentiableAt (by simp))
    ((hc'.comp _ hP.contMDiffAt).mdifferentiableAt (by simp)),
    mfderiv_comp _ (hc'.mdifferentiableAt (by simp)) (hP.mdifferentiableAt (by simp))]
  have hcx : Function.Injective (mfderiv ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) c
      (Prod.map ρ id (e x, t))) := hx ▸ hc.2
  exact (hf' _).comp (hcx.comp hD')

end Cylinder

/-- A point of the left summand is off two sets when it is off the left one. -/
theorem inl_mem_iff {α β : Type*} {A : Set α} {A' : Set β} {y : α} :
    Sum.inl y ∈ (Sum.inl '' A ∪ Sum.inr '' A')ᶜ ↔ y ∈ Aᶜ := by simp

/-- A point of the right summand is off two sets when it is off the right one. -/
theorem inr_mem_iff {α β : Type*} {A : Set α} {A' : Set β} {y : β} :
    Sum.inr y ∈ (Sum.inl '' A ∪ Sum.inr '' A')ᶜ ↔ y ∈ A'ᶜ := by simp

/-- The union of the images of a joined family. -/
theorem iUnion_append {α β : Type*} (B : Fin r → Set α) (B' : Fin r' → Set β) :
    ⋃ a, Fin.append (fun a => (Sum.inl '' B a : Set (α ⊕ β))) (fun a => Sum.inr '' B' a) a =
      Sum.inl '' (⋃ a, B a) ∪ Sum.inr '' ⋃ a, B' a := by
  ext x
  simp only [mem_iUnion, image_iUnion, mem_union]
  constructor
  · rintro ⟨a, ha⟩
    induction a using Fin.addCases with
    | left a => exact Or.inl ⟨a, by rwa [Fin.append_left] at ha⟩
    | right a => exact Or.inr ⟨a, by rwa [Fin.append_right] at ha⟩
  · rintro (⟨a, ha⟩ | ⟨a, ha⟩)
    · exact ⟨Fin.castAdd r' a, by rwa [Fin.append_left]⟩
    · exact ⟨Fin.natAdd r a, by rwa [Fin.append_right]⟩

/-- The handle has unique differentials. -/
theorem uniqueMDiffOn_handle :
    UniqueMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin m))
      (closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×ˢ
        closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) :=
  uniqueMDiffOn_iff_uniqueDiffOn.2 <|
    (uniqueDiffOn_convex (convex_closedBall 0 1)
      ⟨0, ball_subset_interior_closedBall (mem_ball_self one_pos)⟩).prod
    (uniqueDiffOn_convex (convex_closedBall 0 1)
      ⟨0, ball_subset_interior_closedBall (mem_ball_self one_pos)⟩)

/-- A map of a handle that is smooth with injective differential remains so after an immersion. -/
theorem contMDiffWithinAt_handle_comp {W X : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) W] [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) X] {f : W → X}
    (hf : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f)
    (hf' : ∀ w, Function.Injective (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f w))
    {g : EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin m) → W}
    {q : EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin m)}
    (hq : q ∈ closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×ˢ
      closedBall (0 : EuclideanSpace ℝ (Fin m)) 1)
    (hg : ContMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin m))
        (𝓡∂ (n + 1)) ∞ g (closedBall 0 1 ×ˢ closedBall 0 1) q ∧
      Function.Injective
        (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin m))
          (𝓡∂ (n + 1)) g (closedBall 0 1 ×ˢ closedBall 0 1) q)) :
    ContMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin m))
        (𝓡∂ (n + 1)) ∞ (f ∘ g) (closedBall 0 1 ×ˢ closedBall 0 1) q ∧
      Function.Injective
        (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin m))
          (𝓡∂ (n + 1)) (f ∘ g) (closedBall 0 1 ×ˢ closedBall 0 1) q) := by
  refine ⟨hf.contMDiffAt.comp_contMDiffWithinAt _ hg.1, ?_⟩
  rw [mfderiv_comp_mfderivWithin _ (hf.mdifferentiableAt (by simp))
    (hg.1.mdifferentiableWithinAt (by simp)) (uniqueMDiffOn_handle q hq)]
  exact (hf' _).comp hg.2

/-- **The disjoint union of two traces** is the trace of the union of the two families. -/
theorem isLinkTrace_sum [NeZero n] {M N M' N' : BordismB.ClosedOrientedManifold n}
    {W : BordismB M N} {W' : BordismB M' N'} {S : Fin r → Embedding M.orientation k m}
    {S' : Fin r' → Embedding M'.orientation k m}
    (h : IsLinkTrace S N.orientation W.orientation (Sum.elim W.inEnd W.outEnd))
    (h' : IsLinkTrace S' N'.orientation W'.orientation (Sum.elim W'.inEnd W'.outEnd)) :
    IsLinkTrace (M := M.carrier ⊕ M'.carrier) (N := N.carrier ⊕ N'.carrier)
      (W := W.carrier ⊕ W'.carrier) (o := M.orientation.sum M'.orientation)
      (Fin.append (fun a => (S a).inl M'.orientation) fun a => (S' a).inr M.orientation)
      (N.orientation.sum N'.orientation) (W.orientation.sum W'.orientation)
      (Sum.elim (W.sum W').inEnd (W.sum W').outEnd) := by
  obtain ⟨c, g, hc, hg, hgi, hd, hcov, hglue, hoff, hcs, hgs, hin, -, -, hkm, i, B, hB, hi, hinj,
    hpres, himg, htop, htube⟩ := h
  obtain ⟨c', g', hc', hg', hgi', hd', hcov', hglue', hoff', hcs', hgs', hin', -, -, -, i', B',
    hB', hi', hinj', hpres', himg', htop', htube'⟩ := h'
  let C : (M.carrier ⊕ M'.carrier) × unitInterval → W.carrier ⊕ W'.carrier := fun p =>
    Sum.elim (fun x => Sum.inl (c (x, p.2))) (fun x => Sum.inr (c' (x, p.2))) p.1
  let G : Fin (r + r') → EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin m) →
      W.carrier ⊕ W'.carrier :=
    Fin.append (fun a => Sum.inl ∘ g a) fun a => Sum.inr ∘ g' a
  have hGl : ∀ a, G (Fin.castAdd r' a) = Sum.inl ∘ g a := fun a => Fin.append_left _ _ a
  have hGr : ∀ a, G (Fin.natAdd r a) = Sum.inr ∘ g' a := fun a => Fin.append_right _ _ a
  have hl : ∀ w, Function.Injective (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1))
      (Sum.inl : W.carrier → W.carrier ⊕ W'.carrier) w) := fun w => by
    rw [mfderiv_sumInl (p := (Sum.inl w : W.carrier ⊕ W'.carrier))]
    exact Function.injective_id
  have hr : ∀ w, Function.Injective (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1))
      (Sum.inr : W'.carrier → W.carrier ⊕ W'.carrier) w) := fun w => by
    rw [mfderiv_sumInr]
    exact Function.injective_id
  have hSl : ∀ a, Fin.append (fun a => (S a).inl M'.orientation)
      (fun a => (S' a).inr M.orientation) (Fin.castAdd r' a) = (S a).inl M'.orientation :=
    fun a => Fin.append_left _ _ a
  have hSr : ∀ a, Fin.append (fun a => (S a).inl M'.orientation)
      (fun a => (S' a).inr M.orientation) (Fin.natAdd r a) = (S' a).inr M.orientation :=
    fun a => Fin.append_right _ _ a
  refine ⟨C, G, ?_, fun a => ?_, fun a => ?_, fun a b hab => ?_, ?_, fun a p => ?_,
    fun a z q hq hz => ?_, fun z hz => ?_, fun a q hq hne => ?_, ?_,
    (W.sum W').contMDiff_sumElim_ends, (W.sum W').isBoundary_sumElim_ends, hkm, Sum.map i i',
    Fin.append (fun a => Sum.inl '' B a) fun a => Sum.inr '' B' a, fun a => ?_, ?_⟩
  · refine Continuous.isClosedEmbedding ?_ ?_
    · have : C = Sum.map c c' ∘ Homeomorph.sumProdDistrib := by
        funext p
        obtain ⟨x | x, t⟩ := p <;> rfl
      rw [this]
      exact (hc.continuous.sumMap hc'.continuous).comp Homeomorph.sumProdDistrib.continuous
    · rintro ⟨x | x, t⟩ ⟨y | y, s⟩ h
      · have := hc.injective (Sum.inl_injective h)
        exact Prod.ext (congrArg Sum.inl (Prod.mk.inj this).1) (Prod.mk.inj this).2
      · exact absurd h Sum.inl_ne_inr
      · exact absurd h Sum.inr_ne_inl
      · have := hc'.injective (Sum.inr_injective h)
        exact Prod.ext (congrArg Sum.inr (Prod.mk.inj this).1) (Prod.mk.inj this).2
  · induction a using Fin.addCases with
    | left a => exact hGl a ▸ continuous_inl.comp_continuousOn (hg a)
    | right a => exact hGr a ▸ continuous_inr.comp_continuousOn (hg' a)
  · induction a using Fin.addCases with
    | left a => exact hGl a ▸ Sum.inl_injective.comp_injOn (hgi a)
    | right a => exact hGr a ▸ Sum.inr_injective.comp_injOn (hgi' a)
  · induction a using Fin.addCases with
    | left a =>
      induction b using Fin.addCases with
      | left b =>
        rw [hGl, hGl, image_comp, image_comp, disjoint_image_iff Sum.inl_injective]
        exact hd fun h => hab (congrArg _ h)
      | right b =>
        rw [hGl, hGr, image_comp, image_comp]
        exact Set.disjoint_image_inl_image_inr
    | right a =>
      induction b using Fin.addCases with
      | left b =>
        rw [hGl, hGr, image_comp, image_comp]
        exact Set.disjoint_image_inl_image_inr.symm
      | right b =>
        rw [hGr, hGr, image_comp, image_comp, disjoint_image_iff Sum.inr_injective]
        exact hd' fun h => hab (congrArg _ h)
  · refine eq_univ_of_forall fun w => ?_
    rcases w with w | w
    · rcases hcov.symm ▸ mem_univ w with ⟨⟨x, t⟩, rfl⟩ | hw
      · exact Or.inl ⟨(Sum.inl x, t), rfl⟩
      · obtain ⟨a, q, hq, rfl⟩ := mem_iUnion.1 hw
        exact Or.inr (mem_iUnion.2 ⟨Fin.castAdd r' a, q, hq, by rw [hGl]; rfl⟩)
    · rcases hcov'.symm ▸ mem_univ w with ⟨⟨x, t⟩, rfl⟩ | hw
      · exact Or.inl ⟨(Sum.inr x, t), rfl⟩
      · obtain ⟨a, q, hq, rfl⟩ := mem_iUnion.1 hw
        exact Or.inr (mem_iUnion.2 ⟨Fin.natAdd r a, q, hq, by rw [hGr]; rfl⟩)
  · induction a using Fin.addCases with
    | left a =>
      rw [hGl, hSl]
      exact congrArg Sum.inl (hglue a p)
    | right a =>
      rw [hGr, hSr]
      exact congrArg Sum.inr (hglue' a p)
  · obtain ⟨x | x, t⟩ := z
    · induction a using Fin.addCases with
      | left a => exact hoff a (x, t) q hq (Sum.inl_injective (hz.trans (congrFun (hGl a) q)))
      | right a => exact absurd (hz.trans (congrFun (hGr a) q)) Sum.inl_ne_inr
    · induction a using Fin.addCases with
      | left a => exact absurd (hz.trans (congrFun (hGl a) q)) Sum.inr_ne_inl
      | right a => exact hoff' a (x, t) q hq (Sum.inr_injective (hz.trans (congrFun (hGr a) q)))
  · obtain ⟨x | x, t⟩ := z
    · refine contMDiffAt_cylinder_of_retraction (ρ := Sum.elim id fun _ => x) (f := Sum.inl)
        (c := c) ContMDiff.inl (ContMDiff.sumElim contMDiff_id contMDiff_const) (fun _ => rfl)
        ContMDiff.inl hl ?_ (hcs (x, t) fun ⟨h, a, p, hp, hx⟩ =>
          hz ⟨h, Fin.castAdd r' a, p, hp, ?_⟩)
      · filter_upwards [(isOpen_range_inl.preimage continuous_fst).mem_nhds
          (show (Sum.inl x, t).1 ∈ range Sum.inl from mem_range_self x)] with p hp
        obtain ⟨y, hy⟩ := hp
        obtain ⟨q, s⟩ := p
        obtain rfl : Sum.inl y = q := hy
        rfl
      · rw [hSl]
        exact congrArg Sum.inl hx
    · refine contMDiffAt_cylinder_of_retraction (ρ := Sum.elim (fun _ => x) id) (f := Sum.inr)
        (c := c') ContMDiff.inr (ContMDiff.sumElim contMDiff_const contMDiff_id) (fun _ => rfl)
        ContMDiff.inr hr ?_ (hcs' (x, t) fun ⟨h, a, p, hp, hx⟩ =>
          hz ⟨h, Fin.natAdd r a, p, hp, ?_⟩)
      · filter_upwards [(isOpen_range_inr.preimage continuous_fst).mem_nhds
          (show (Sum.inr x, t).1 ∈ range Sum.inr from mem_range_self x)] with p hp
        obtain ⟨y, hy⟩ := hp
        obtain ⟨q, s⟩ := p
        obtain rfl : Sum.inr y = q := hy
        rfl
      · rw [hSr]
        exact congrArg Sum.inr hx
  · induction a using Fin.addCases with
    | left a =>
      rw [hGl]
      exact contMDiffWithinAt_handle_comp ContMDiff.inl hl hq (hgs a q hq hne)
    | right a =>
      rw [hGr]
      exact contMDiffWithinAt_handle_comp ContMDiff.inr hr hq (hgs' a q hq hne)
  · rintro (x | x)
    · exact congrArg Sum.inl (hin x)
    · exact congrArg Sum.inr (hin' x)
  · induction a using Fin.addCases with
    | left a =>
      rw [hSl, Fin.append_left]
      exact (hB a).inl _ _
    | right a =>
      rw [hSr, Fin.append_right]
      exact (hB' a).inr _ _
  · have hcore : ⋃ a, (Fin.append (fun a => (S a).inl M'.orientation)
        (fun a => (S' a).inr M.orientation) a).core =
          Sum.inl '' (⋃ a, (S a).core) ∪ Sum.inr '' ⋃ a, (S' a).core := by
      refine (iUnion_congr fun a => ?_).trans (iUnion_append _ _)
      induction a using Fin.addCases with
      | left a =>
        rw [hSl, Fin.append_left]
        exact range_comp Sum.inl _
      | right a =>
        rw [hSr, Fin.append_right]
        exact range_comp Sum.inr _
    rw [iUnion_append, hcore]
    refine ⟨?_, ?_, ?_, ?_, ?_, fun a => ?_⟩
    · rintro (y | y) hy
      · have hmaps : MapsTo (Sum.elim id fun _ => y)
            (Sum.inl '' (⋃ a, B a) ∪ Sum.inr '' ⋃ a, B' a)ᶜ (⋃ a, B a)ᶜ := by
          rintro (z | z) hz
          · exact inl_mem_iff.1 hz
          · exact inl_mem_iff.1 hy
        refine (ContMDiff.inl.contMDiffAt.comp_contMDiffWithinAt (Sum.inl y)
          ((hi y (inl_mem_iff.1 hy)).comp (Sum.inl y : N.carrier ⊕ N'.carrier)
          (ContMDiff.sumElim contMDiff_id contMDiff_const _).contMDiffWithinAt
            hmaps)).congr_of_eventuallyEq ?_ rfl
        filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_range_inl.mem_nhds (mem_range_self y))]
          with p hp
        obtain ⟨z, rfl⟩ := hp
        rfl
      · have hmaps : MapsTo (Sum.elim (fun _ => y) id)
            (Sum.inl '' (⋃ a, B a) ∪ Sum.inr '' ⋃ a, B' a)ᶜ (⋃ a, B' a)ᶜ := by
          rintro (z | z) hz
          · exact inr_mem_iff.1 hy
          · exact inr_mem_iff.1 hz
        refine (ContMDiff.inr.contMDiffAt.comp_contMDiffWithinAt (Sum.inr y)
          ((hi' y (inr_mem_iff.1 hy)).comp (Sum.inr y : N.carrier ⊕ N'.carrier)
          (ContMDiff.sumElim contMDiff_const contMDiff_id _).contMDiffWithinAt
            hmaps)).congr_of_eventuallyEq ?_ rfl
        filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_range_inr.mem_nhds (mem_range_self y))]
          with p hp
        obtain ⟨z, rfl⟩ := hp
        rfl
    · rintro (y | y) hy (z | z) hz h
      · exact congrArg Sum.inl
          (hinj (inl_mem_iff.1 hy) (inl_mem_iff.1 hz) (Sum.inl_injective h))
      · exact absurd h Sum.inl_ne_inr
      · exact absurd h Sum.inr_ne_inl
      · exact congrArg Sum.inr
          (hinj' (inr_mem_iff.1 hy) (inr_mem_iff.1 hz) (Sum.inr_injective h))
    · rintro (y | y) hy
      · exact (Orientation.preservesAt_sumMap_inl_iff _ _ _ _ _ _ _).2 (hpres y (inl_mem_iff.1 hy))
      · exact (Orientation.preservesAt_sumMap_inr_iff _ _ _ _ _ _ _).2 (hpres' y (inr_mem_iff.1 hy))
    · ext x
      rcases x with x | x
      · rw [inl_mem_iff, ← himg]
        constructor
        · rintro ⟨y | y, hy, h⟩
          · exact ⟨y, inl_mem_iff.1 hy, Sum.inl_injective h⟩
          · exact absurd h Sum.inr_ne_inl
        · rintro ⟨y, hy, rfl⟩
          exact ⟨Sum.inl y, inl_mem_iff.2 hy, rfl⟩
      · rw [inr_mem_iff, ← himg']
        constructor
        · rintro ⟨y | y, hy, h⟩
          · exact absurd h Sum.inl_ne_inr
          · exact ⟨y, inr_mem_iff.1 hy, Sum.inr_injective h⟩
        · rintro ⟨y, hy, rfl⟩
          exact ⟨Sum.inr y, inr_mem_iff.2 hy, rfl⟩
    · rintro (y | y) hy h
      · refine congrArg Sum.inl (htop y (inl_mem_iff.1 hy) fun a ⟨p, hp⟩ =>
          h (Fin.castAdd r' a) ⟨p, ?_⟩)
        rw [hSl]
        exact congrArg Sum.inl hp
      · refine congrArg Sum.inr (htop' y (inr_mem_iff.1 hy) fun a ⟨p, hp⟩ =>
          h (Fin.natAdd r a) ⟨p, ?_⟩)
        rw [hSr]
        exact congrArg Sum.inr hp
    · induction a using Fin.addCases with
      | left a =>
        rw [hGl, hSl]
        rintro (y | y) hy p hp
        · exact congrArg Sum.inl (htube a y (inl_mem_iff.1 hy) p (Sum.inl_injective hp))
        · exact absurd hp Sum.inl_ne_inr
      | right a =>
        rw [hGr, hSr]
        rintro (y | y) hy p hp
        · exact absurd hp Sum.inr_ne_inl
        · exact congrArg Sum.inr (htube' a y (inr_mem_iff.1 hy) p (Sum.inr_injective hp))

end Manifold.FramedSphere

end
