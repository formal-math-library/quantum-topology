/-
Products of sections on a disjoint union of three surfaces.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Union.Equiv
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Union.PieceImage

/-!
# Associativity of products of sections

The diffeomorphism which moves the brackets of a disjoint union of three carries a product of
three sections, bracketed one way, to the product bracketed the other way.

## Main results

* `FarTopology.ConformalBlocks.IsSplit.assoc`: the image of a curve split twice splits.
* `FarTopology.ConformalBlocks.isPushforward_sectionProduct_assoc`: the products correspond.
-/

open Set Filter Function Topology BordismB BordismB.MarkedSurface CFT LieAlgebra
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace FarTopology.ConformalBlocks

variable {S T U : MarkedSurface} {n : ℕ}

/-- Moving the brackets of a disjoint union of three, as a diffeomorphism of marked surfaces. -/
def assocDiffeo (S T U : MarkedSurface) :
    Morphism.MarkedDiffeo ((S.union T).union U) (S.union (T.union U)) :=
  ⟨ClosedOrientedManifold.sumAssoc S.surface T.surface U.surface, isMarkedDiffeo_sumAssoc S T U⟩

/-- The image under a diffeomorphism has its further points in the parts to which those of the
curve are carried. -/
theorem PointedCurve.IsImage.point_mem_range {W W' A : MarkedSurface}
    {φ : Morphism.MarkedDiffeo W W'} {c : PointedCurve W n} {c' : PointedCurve W' n}
    (h : PointedCurve.IsImage φ c c') {ι : A.surface.carrier → W.surface.carrier}
    {ι' : A.surface.carrier → W'.surface.carrier} (hsq : ∀ x, φ.1 (ι x) = ι' x) {i : Fin n}
    (hi : c.point (.inr i) ∈ range ι) : c'.point (.inr i) ∈ range ι' := by
  obtain ⟨x, hx⟩ := hi
  exact ⟨x, (hsq x).symm.trans ((congrArg φ.1 hx).trans (h.2.1 i).symm)⟩

/-- The numbering of the further points for the brackets moved. -/
def assocSplit {m m₁ m₂ m₃ : ℕ} (v : Fin m ⊕ Fin m₃ ≃ Fin n) (u : Fin m₁ ⊕ Fin m₂ ≃ Fin m) :
    Fin m₁ ⊕ Fin (m₂ + m₃) ≃ Fin n :=
  ((Equiv.refl (Fin m₁)).sumCongr finSumFinEquiv.symm).trans
    ((Equiv.sumAssoc _ _ _).symm.trans ((u.sumCongr (Equiv.refl (Fin m₃))).trans v))

variable {m m₁ m₂ m₃ : ℕ} {v : Fin m ⊕ Fin m₃ ≃ Fin n} {u : Fin m₁ ⊕ Fin m₂ ≃ Fin m}

/-- The middle numbers of the moved brackets. -/
theorem assocSplit_castAdd (k : Fin m₂) :
    assocSplit v u (.inr (Fin.castAdd m₃ k)) = v (.inl (u (.inr k))) := by
  simp [assocSplit]

/-- The last numbers of the moved brackets. -/
theorem assocSplit_natAdd (k : Fin m₃) :
    assocSplit v u (.inr (Fin.natAdd m₂ k)) = v (.inr k) := by
  simp [assocSplit]

variable {c : PointedCurve ((S.union T).union U) n} {c' : PointedCurve (S.union (T.union U)) n}
  {hv : IsSplit c v}

/-- The image of a curve split twice splits with the brackets moved. -/
theorem IsSplit.assoc (hu : IsSplit hv.left u)
    (h : PointedCurve.IsImage (assocDiffeo S T U) c c') :
    ∃ hv' : IsSplit c' (assocSplit v u), IsSplit hv'.right finSumFinEquiv := by
  have hleft : ∀ i, Sum.inl (hv.left.point (.inr i)) = c.point (.inr (v (.inl i))) := fun i =>
    (isPiece_inl _ _).map_point hv.mem_range_inl_iff (.inr i)
  have hX : ∀ k, c'.point (.inr (v (.inl (u (.inl k))))) ∈ range Sum.inl := fun k => by
    refine h.point_mem_range (A := S) (ι := fun x => Sum.inl (Sum.inl x)) (ι' := Sum.inl)
      (fun _ => rfl) ?_
    obtain ⟨x, hx⟩ := hu.1 k
    exact ⟨x, (congrArg Sum.inl hx).trans (hleft _)⟩
  have hY : ∀ k, c'.point (.inr (v (.inl (u (.inr k))))) ∈
      range fun x => (Sum.inr (Sum.inl x) : (S.union (T.union U)).surface.carrier) := fun k => by
    refine h.point_mem_range (A := T) (ι := fun x => Sum.inl (Sum.inr x))
      (ι' := fun x => Sum.inr (Sum.inl x)) (fun _ => rfl) ?_
    obtain ⟨x, hx⟩ := hu.2 k
    exact ⟨x, (congrArg Sum.inl hx).trans (hleft _)⟩
  have hZ : ∀ k, c'.point (.inr (v (.inr k))) ∈
      range fun x => (Sum.inr (Sum.inr x) : (S.union (T.union U)).surface.carrier) := fun k =>
    h.point_mem_range (A := U) (ι := Sum.inr) (ι' := fun x => Sum.inr (Sum.inr x)) (fun _ => rfl)
      (hv.2 k)
  have hv' : IsSplit c' (assocSplit v u) := ⟨fun k => hX k, fun k => by
    induction k using Fin.addCases with
    | left k => rw [assocSplit_castAdd]; obtain ⟨x, hx⟩ := hY k; exact ⟨_, hx⟩
    | right k => rw [assocSplit_natAdd]; obtain ⟨x, hx⟩ := hZ k; exact ⟨_, hx⟩⟩
  have hright : ∀ i,
      Sum.inr (hv'.right.point (.inr i)) = c'.point (.inr (assocSplit v u (.inr i))) := fun i =>
    (isPiece_inr _ _).map_point hv'.mem_range_inr_iff (.inr i)
  refine ⟨hv', fun k => ?_, fun k => ?_⟩
  · obtain ⟨x, hx⟩ := hY k
    refine ⟨x, Sum.inr_injective (hx.trans ?_)⟩
    rw [← assocSplit_castAdd (v := v) (u := u)]
    exact (hright _).symm
  · obtain ⟨x, hx⟩ := hZ k
    refine ⟨x, Sum.inr_injective (hx.trans ?_)⟩
    rw [← assocSplit_natAdd (v := v) (u := u)]
    exact (hright _).symm

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ}

/-- Restrictions which correspond to one another under a diffeomorphism fixing the part have the
same values of sections. -/
theorem sectionForm_restrictCurve_eq {A W W' : MarkedSurface}
    {ι : A.surface.carrier → W.surface.carrier} {e : A.points → W.points}
    {ι' : A.surface.carrier → W'.surface.carrier} {e' : A.points → W'.points}
    (h : IsPiece ι e) (h' : IsPiece ι' e') {φ : Morphism.MarkedDiffeo W W'}
    (hsq : ∀ x, φ.1 (ι x) = ι' x) {c : PointedCurve W n} {c' : PointedCurve W' n}
    (hc : PointedCurve.IsImage φ c c') {k : ℕ} {j : Fin k ↪ Fin n}
    (hj : ∀ i, c.point (.inr i) ∈ range ι ↔ i ∈ range j)
    (hj' : ∀ i, c'.point (.inr i) ∈ range ι' ↔ i ∈ range j) {l : A.points → Weight N K}
    (Φ : flatSections hN l) :
    sectionForm hN l (h.restrictCurve c j hj) Φ = sectionForm hN l (h'.restrictCurve c' j hj') Φ :=
  (isPropagation_sectionForm
    ((PointedCurve.IsImage.refl (h.restrictCurve c j hj)).isExtension_refl
      (h.isImage_restrictCurve h' (ψ := ⟨_, Morphism.isMarkedDiffeo_refl A⟩) hsq hc hj hj')) Φ).eq_of_refl

/-- The numbers of the points in a part of a part are those of the composite numbering. -/
theorem mem_range_comp_iff {A W V : Type} {ι : A → W} {κ : W → V} (hκ : Injective κ) {k k' : ℕ}
    {p : Fin n → V} {q : Fin k' → W} {j : Fin k ↪ Fin k'} {j' : Fin k' ↪ Fin n}
    (hj' : ∀ i, p i ∈ range κ ↔ i ∈ range j') (hj : ∀ i, q i ∈ range ι ↔ i ∈ range j)
    (hq : ∀ i, κ (q i) = p (j' i)) (i : Fin n) :
    p i ∈ range (κ ∘ ι) ↔ i ∈ range (j.trans j') := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨l, rfl⟩ := (hj' i).1 ⟨ι x, hx⟩
    obtain ⟨l', rfl⟩ := (hj l).1 ⟨x, hκ (hx.trans (hq l).symm)⟩
    exact ⟨l', rfl⟩
  · rintro ⟨l', rfl⟩
    obtain ⟨x, hx⟩ := (hj (j l')).2 ⟨l', rfl⟩
    exact ⟨x, (congrArg κ hx).trans (hq _)⟩

/-- A part of a part of a restricted curve gives the values of the restriction to the composite
part. -/
theorem sectionForm_restrictCurve_trans {A W V : MarkedSurface}
    {ι : A.surface.carrier → W.surface.carrier} {e : A.points → W.points}
    {κ : W.surface.carrier → V.surface.carrier} {f : W.points → V.points}
    (h : IsPiece ι e) (h' : IsPiece κ f) {c : PointedCurve V n} {k k' : ℕ} {j : Fin k ↪ Fin k'}
    {j' : Fin k' ↪ Fin n} {J : Fin k ↪ Fin n} (hJ : J = j.trans j')
    (hj' : ∀ i, c.point (.inr i) ∈ range κ ↔ i ∈ range j')
    (hj : ∀ i, (h'.restrictCurve c j' hj').point (.inr i) ∈ range ι ↔ i ∈ range j)
    (hJ' : ∀ i, c.point (.inr i) ∈ range (κ ∘ ι) ↔ i ∈ range J)
    {l : A.points → Weight N K} (Φ : flatSections hN l) :
    sectionForm hN l ((h.trans h').restrictCurve c J hJ') Φ =
      sectionForm hN l (h.restrictCurve (h'.restrictCurve c j' hj') j hj) Φ := by
  subst hJ
  exact (isPropagation_sectionForm
    (h.isExtension_restrictCurve_trans h' hj' hJ' hj) Φ).eq_of_refl

variable {m m₁ m₂ m₃ : ℕ} {v : Fin m ⊕ Fin m₃ ≃ Fin n} {u : Fin m₁ ⊕ Fin m₂ ≃ Fin m}
  {c : PointedCurve ((S.union T).union U) n} {c' : PointedCurve (S.union (T.union U)) n}
  {hv : IsSplit c v} (hu : IsSplit hv.left u)
  (h : PointedCurve.IsImage (assocDiffeo S T U) c c') (hv' : IsSplit c' (assocSplit v u))

include hu in
/-- The further points in the first of three summands, numbered with the brackets on the left. -/
theorem mem_range_inl_inl_iff (i : Fin n) :
    c.point (.inr i) ∈ range ((Sum.inl : (S.union T).surface.carrier → _) ∘ Sum.inl) ↔
      i ∈ range ((leftEmb u).trans (leftEmb v)) :=
  mem_range_comp_iff Sum.inl_injective hv.mem_range_inl_iff hu.mem_range_inl_iff
    (fun k => (isPiece_inl (S.union T) U).map_point hv.mem_range_inl_iff (.inr k)) i

include hu in
/-- The further points in the second of three summands, numbered with the brackets on the
left. -/
theorem mem_range_inl_inr_iff (i : Fin n) :
    c.point (.inr i) ∈ range ((Sum.inl : (S.union T).surface.carrier → _) ∘ Sum.inr) ↔
      i ∈ range ((rightEmb u).trans (leftEmb v)) :=
  mem_range_comp_iff Sum.inl_injective hv.mem_range_inl_iff hu.mem_range_inr_iff
    (fun k => (isPiece_inl (S.union T) U).map_point hv.mem_range_inl_iff (.inr k)) i

include hu h in
/-- The values at the first of three restrictions agree. -/
theorem sectionForm_assoc_left {l : S.points → Weight N K} (Φ : flatSections hN l) :
    sectionForm hN l hu.left Φ = sectionForm hN l hv'.left Φ :=
  (sectionForm_restrictCurve_trans (isPiece_inl S T) (isPiece_inl (S.union T) U) rfl
      hv.mem_range_inl_iff hu.mem_range_inl_iff (mem_range_inl_inl_iff hu) Φ).symm.trans
    (sectionForm_restrictCurve_eq ((isPiece_inl S T).trans (isPiece_inl (S.union T) U))
      (isPiece_inl S (T.union U)) (fun _ => rfl) h (mem_range_inl_inl_iff hu)
      hv'.mem_range_inl_iff Φ)

include hu h in
/-- The values at the second of three restrictions agree. -/
theorem sectionForm_assoc_middle (hu' : IsSplit hv'.right finSumFinEquiv)
    {l : T.points → Weight N K} (Φ : flatSections hN l) :
    sectionForm hN l hu.right Φ = sectionForm hN l hu'.left Φ := by
  have he : (rightEmb u).trans (leftEmb v) =
      (leftEmb finSumFinEquiv).trans (rightEmb (assocSplit v u)) :=
    Embedding.ext fun k => (assocSplit_castAdd k).symm
  have hj : ∀ i, c'.point (.inr i) ∈
      range ((Sum.inr : (T.union U).surface.carrier → _) ∘ Sum.inl) ↔
        i ∈ range ((rightEmb u).trans (leftEmb v)) := fun i => by
    rw [he]
    exact mem_range_comp_iff Sum.inr_injective hv'.mem_range_inr_iff hu'.mem_range_inl_iff
      (fun k => (isPiece_inr S (T.union U)).map_point hv'.mem_range_inr_iff (.inr k)) i
  exact (sectionForm_restrictCurve_trans (isPiece_inr S T) (isPiece_inl (S.union T) U) rfl
      hv.mem_range_inl_iff hu.mem_range_inr_iff (mem_range_inl_inr_iff hu) Φ).symm.trans
    ((sectionForm_restrictCurve_eq ((isPiece_inr S T).trans (isPiece_inl (S.union T) U))
      ((isPiece_inl T U).trans (isPiece_inr S (T.union U))) (fun _ => rfl) h
      (mem_range_inl_inr_iff hu) hj Φ).trans
      (sectionForm_restrictCurve_trans (isPiece_inl T U) (isPiece_inr S (T.union U)) he
        hv'.mem_range_inr_iff hu'.mem_range_inl_iff hj Φ))

include h in
/-- The values at the last of three restrictions agree. -/
theorem sectionForm_assoc_right (hu' : IsSplit hv'.right finSumFinEquiv)
    {l : U.points → Weight N K} (Φ : flatSections hN l) :
    sectionForm hN l hv.right Φ = sectionForm hN l hu'.right Φ := by
  have he : rightEmb v = (rightEmb finSumFinEquiv).trans (rightEmb (assocSplit v u)) :=
    Embedding.ext fun k => (assocSplit_natAdd k).symm
  have hj : ∀ i, c'.point (.inr i) ∈
      range ((Sum.inr : (T.union U).surface.carrier → _) ∘ Sum.inr) ↔
        i ∈ range (rightEmb v) := fun i => by
    rw [he]
    exact mem_range_comp_iff Sum.inr_injective hv'.mem_range_inr_iff hu'.mem_range_inr_iff
      (fun k => (isPiece_inr S (T.union U)).map_point hv'.mem_range_inr_iff (.inr k)) i
  exact (sectionForm_restrictCurve_eq (isPiece_inr (S.union T) U)
    ((isPiece_inr T U).trans (isPiece_inr S (T.union U))) (fun _ => rfl) h
    hv.mem_range_inr_iff hj Φ).trans
    (sectionForm_restrictCurve_trans (isPiece_inr T U) (isPiece_inr S (T.union U)) he
      hv'.mem_range_inr_iff hu'.mem_range_inr_iff hj Φ)

variable {l : ((S.union T).union U).points → Weight N K}
  {l₁₂ : (S.union T).points → Weight N K} {l' : (S.union (T.union U)).points → Weight N K}
  {l₂₃ : (T.union U).points → Weight N K} {l₁ : S.points → Weight N K}
  {l₂ : T.points → Weight N K} {l₃ : U.points → Weight N K}
  (hl₁₂ : ∀ p, l (MarkedSurface.sumInl (S.union T) U p) = l₁₂ p)
  (hl₃ : ∀ p, l (MarkedSurface.sumInr (S.union T) U p) = l₃ p)
  (ha₁ : ∀ p, l₁₂ (MarkedSurface.sumInl S T p) = l₁ p)
  (ha₂ : ∀ p, l₁₂ (MarkedSurface.sumInr S T p) = l₂ p)
  (hl₁ : ∀ p, l' (MarkedSurface.sumInl S (T.union U) p) = l₁ p)
  (hl₂₃ : ∀ p, l' (MarkedSurface.sumInr S (T.union U) p) = l₂₃ p)
  (hb₂ : ∀ p, l₂₃ (MarkedSurface.sumInl T U p) = l₂ p)
  (hb₃ : ∀ p, l₂₃ (MarkedSurface.sumInr T U p) = l₃ p)
  (hl : ∀ p : ((S.union T).union U).points, l' ⟨(assocDiffeo S T U).1 p,
    ((assocDiffeo S T U).2.apply_mem_points_iff p).2 p.2⟩ = l p)

/-- **Products of three forms correspond** when the brackets are moved. -/
theorem isPushforward_productForm_assoc (a : Module.Dual ℂ (StateSpace hN l₁ m₁))
    (b : Module.Dual ℂ (StateSpace hN l₂ m₂)) (d : Module.Dual ℂ (StateSpace hN l₃ m₃)) :
    IsPushforward hN (assocDiffeo S T U) l l' hl
      (productForm hN hl₁₂ hl₃ v (productForm hN ha₁ ha₂ u (a ⊗ₜ b) ⊗ₜ d))
      (productForm hN hl₁ hl₂₃ (assocSplit v u)
        (a ⊗ₜ productForm hN hb₂ hb₃ finSumFinEquiv (b ⊗ₜ d))) := by
  intro w w' h₁ h₂
  rw [productForm_tprod, productForm_tprod, productForm_tprod, productForm_tprod, mul_assoc]
  refine congrArg₂ (· * ·) (congrArg a (congrArg _ (funext fun i => ?_)))
    (congrArg₂ (· * ·) (congrArg b (congrArg _ (funext fun i => ?_)))
      (congrArg d (congrArg _ (funext fun i => ?_))))
  · rcases i with p | k
    · exact eq_of_heq ((heq_moduleCast _ _).symm.trans ((heq_moduleCast _ _).trans
        ((heq_of_eq (h₁ (MarkedSurface.sumInl _ _ (MarkedSurface.sumInl _ _ p)))).trans
          ((heq_moduleCast _ _).trans (heq_moduleCast _ _)))))
    · exact h₂ _
  · rcases i with p | k
    · exact eq_of_heq ((heq_moduleCast _ _).symm.trans ((heq_moduleCast _ _).symm.trans
        ((heq_moduleCast _ _).trans
          ((heq_of_eq (h₁ (MarkedSurface.sumInl _ _ (MarkedSurface.sumInr _ _ p)))).trans
            ((heq_moduleCast _ _).trans (heq_moduleCast _ _))))))
    · show w' (.inr (assocSplit v u (.inr (Fin.castAdd m₃ k)))) = _
      rw [assocSplit_castAdd]
      exact h₂ _
  · rcases i with p | k
    · exact eq_of_heq ((heq_moduleCast _ _).symm.trans ((heq_moduleCast _ _).symm.trans
        ((heq_moduleCast _ _).trans
          ((heq_of_eq (h₁ (MarkedSurface.sumInr _ _ p))).trans (heq_moduleCast _ _)))))
    · show w' (.inr (assocSplit v u (.inr (Fin.natAdd m₂ k)))) = _
      rw [assocSplit_natAdd]
      exact h₂ _

include h in
/-- **The products of three sections correspond** at a curve and at its image with the brackets
moved. -/
theorem isPushforward_sectionProduct_assoc (Φ : flatSections hN l₁) (Ψ : flatSections hN l₂)
    (Θ : flatSections hN l₃) :
    IsPushforward hN (assocDiffeo S T U) l l' hl
      ((sectionProduct hl₁₂ hl₃ (sectionProduct ha₁ ha₂ (Φ ⊗ₜ Ψ) ⊗ₜ Θ)).1 n c)
      ((sectionProduct hl₁ hl₂₃ (Φ ⊗ₜ sectionProduct hb₂ hb₃ (Ψ ⊗ₜ Θ))).1 n c') := by
  obtain ⟨k, k₃, v, hv⟩ := exists_isSplit c
  obtain ⟨k₁, k₂, u, hu⟩ := exists_isSplit hv.left
  obtain ⟨hv', hu'⟩ := IsSplit.assoc hu h
  rw [sectionProduct_apply _ _ hv, sectionProduct_apply _ _ hv']
  simp only [splitValue, LinearMap.comp_apply, TensorProduct.map_tmul]
  simp only [sectionForm_apply (hv.left), sectionForm_apply (hv'.right)]
  rw [sectionProduct_apply _ _ hu, sectionProduct_apply _ _ hu']
  simp only [splitValue, LinearMap.comp_apply, TensorProduct.map_tmul]
  rw [sectionForm_assoc_left hu h hv', sectionForm_assoc_middle hu h hv' hu',
    sectionForm_assoc_right (u := u) h hv' hu']
  exact isPushforward_productForm_assoc hl₁₂ hl₃ ha₁ ha₂ hl₁ hl₂₃ hb₂ hb₃ hl _ _ _

end FarTopology.ConformalBlocks

end
