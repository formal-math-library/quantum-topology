import Canon.Other.Proofs.Lemmas.Manifold.GlueOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Glue.Reparam
import Canon.Other.Proofs.Lemmas.Manifold.Glue.Sum
import Canon.Other.Proofs.Manifold.Oriented
import Canon.Other.Proofs.Manifold.ProductOrientation

/-!
# Orientations of disjoint unions and maps between them

Maps out of a disjoint union preserve orientations as soon as both restrictions do. In particular
the associativity, symmetry and unit diffeomorphisms of disjoint unions preserve orientations, and
so do the comparisons of glued disjoint unions and of glued spaces with reparametrised seams.
-/

noncomputable section

open Module Set Function Filter
open scoped Manifold Topology ContDiff

namespace Canon

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I 1 M']
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace H' N'] [IsManifold J 1 N']
  {o : ManifoldOrientation I M} {o' : ManifoldOrientation I M'}
  {p : ManifoldOrientation J N} {p' : ManifoldOrientation J N'}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold I 1 M] [IsManifold I 1 M']
  [IsManifold J 1 N] in
theorem mdifferentiableAt_inl (x : M) : MDifferentiableAt I I (@Sum.inl M M') x :=
  (ContMDiff.inl (n := (1 : ℕ∞ω))).mdifferentiable one_ne_zero x

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold I 1 M] [IsManifold I 1 M']
  [IsManifold J 1 N] in
theorem mdifferentiableAt_inr (x : M') : MDifferentiableAt I I (@Sum.inr M M') x :=
  (ContMDiff.inr (n := (1 : ℕ∞ω))).mdifferentiable one_ne_zero x

/-- A map out of a disjoint union preserves orientations if its restrictions to both parts do. -/
theorem IsOrientationPreserving.of_sum {φ : M ⊕ M' → N} (hφ : MDifferentiable I J φ)
    (h₁ : IsOrientationPreserving o p (φ ∘ Sum.inl))
    (h₂ : IsOrientationPreserving o' p (φ ∘ Sum.inr)) :
    IsOrientationPreserving (o.sum o') p φ
  | Sum.inl x => PreservesOrientationAt.of_comp_right
      (o.isOrientationPreserving_inl o' x) (h₁ x) (hφ _) (mdifferentiableAt_inl x)
  | Sum.inr x => PreservesOrientationAt.of_comp_right
      (o.isOrientationPreserving_inr o' x) (h₂ x) (hφ _) (mdifferentiableAt_inr x)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold I 1 M] [IsManifold I 1 M']
  [IsManifold J 1 N] in
/-- The map out of a disjoint union given by two differentiable maps is differentiable. -/
theorem mdifferentiable_sumElim {f : M → N} {g : M' → N} (hf : MDifferentiable I J f)
    (hg : MDifferentiable I J g) : MDifferentiable I J (Sum.elim f g) := by
  rintro (x | x)
  · have h := isLocalDiffeomorph_inl (I := I) (M' := M') (n := (1 : ℕ∞ω)) x
    refine ((hf _).comp _ (h.localInverse_mdifferentiableAt one_ne_zero)).congr_of_eventuallyEq ?_
    filter_upwards [h.localInverse_eventuallyEq_right] with z hz
    exact (congrArg (Sum.elim f g) hz).symm
  · have h := isLocalDiffeomorph_inr (I := I) (M' := M) (n := (1 : ℕ∞ω)) x
    refine ((hg _).comp _ (h.localInverse_mdifferentiableAt one_ne_zero)).congr_of_eventuallyEq ?_
    filter_upwards [h.localInverse_eventuallyEq_right] with z hz
    exact (congrArg (Sum.elim f g) hz).symm

theorem IsOrientationPreserving.sumElim {f : M → N} {g : M' → N}
    (hf : IsOrientationPreserving o p f) (hg : IsOrientationPreserving o' p g)
    (hfd : MDifferentiable I J f) (hgd : MDifferentiable I J g) :
    IsOrientationPreserving (o.sum o') p (Sum.elim f g) :=
  .of_sum (mdifferentiable_sumElim hfd hgd) (by simpa using hf) (by simpa using hg)

theorem IsOrientationPreserving.sumMap {f : M → N} {g : M' → N'}
    (hf : IsOrientationPreserving o p f) (hg : IsOrientationPreserving o' p' g)
    (hfd : MDifferentiable I J f) (hgd : MDifferentiable I J g) :
    IsOrientationPreserving (o.sum o') (p.sum p') (Sum.map f g) :=
  .sumElim ((p.isOrientationPreserving_inl p').comp hf mdifferentiableAt_inl hfd)
    ((p.isOrientationPreserving_inr p').comp hg mdifferentiableAt_inr hgd)
    (fun x => (mdifferentiableAt_inl _).comp x (hfd x))
    (fun x => (mdifferentiableAt_inr _).comp x (hgd x))

theorem isOrientationPreserving_sumComm (o : ManifoldOrientation I M)
    (o' : ManifoldOrientation I M') {n : ℕ∞ω} :
    IsOrientationPreserving (o.sum o') (o'.sum o) (Diffeomorph.sumComm I M n M') := by
  rw [Diffeomorph.sumComm_coe]
  exact .sumElim (o'.isOrientationPreserving_inr o) (o'.isOrientationPreserving_inl o)
    mdifferentiableAt_inr mdifferentiableAt_inl

theorem isOrientationPreserving_sumEmpty [IsEmpty M'] (o : ManifoldOrientation I M)
    (o' : ManifoldOrientation I M') {n : ℕ∞ω} (hn : n ≠ 0) :
    IsOrientationPreserving (o.sum o') o (Diffeomorph.sumEmpty I M (M' := M') n) :=
  .of_sum ((Diffeomorph.sumEmpty I M (M' := M') n).mdifferentiable hn)
    (isOrientationPreserving_id o) fun x => isEmptyElim x

section Assoc

variable {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H M''] [IsManifold I 1 M'']

theorem isOrientationPreserving_sumAssoc (o : ManifoldOrientation I M)
    (o' : ManifoldOrientation I M') (o'' : ManifoldOrientation I M'') {n : ℕ∞ω} (hn : n ≠ 0) :
    IsOrientationPreserving ((o.sum o').sum o'') (o.sum (o'.sum o''))
      (Diffeomorph.sumAssoc I M n M' M'') := by
  set e := Diffeomorph.sumAssoc I M n M' M''
  refine .of_sum (e.mdifferentiable hn) (.of_sum (fun x => (e.mdifferentiable hn _).comp x
    (mdifferentiableAt_inl x)) ?_ ?_) ?_
  · exact o.isOrientationPreserving_inl (o'.sum o'')
  · exact (o.isOrientationPreserving_inr (o'.sum o'')).comp (o'.isOrientationPreserving_inl o'')
      mdifferentiableAt_inr mdifferentiableAt_inl
  · exact (o.isOrientationPreserving_inr (o'.sum o'')).comp (o'.isOrientationPreserving_inr o'')
      mdifferentiableAt_inr mdifferentiableAt_inr

end Assoc

/-- The combination of two maps `M × P → Q`, `M' × P → Q'` preserves orientations if both do. -/
theorem isOrientationPreserving_sumProdMap {EP : Type*} [NormedAddCommGroup EP]
    [NormedSpace ℝ EP] [FiniteDimensional ℝ EP] {HP : Type*} [TopologicalSpace HP]
    {K : ModelWithCorners ℝ EP HP} {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
    [IsManifold I ∞ M] [IsManifold I ∞ M'] [IsManifold K ∞ P] {q : ManifoldOrientation K P}
    {f : M × P → N} {g : M' × P → N'}
    (hf : IsOrientationPreserving (o.prod q) p f) (hg : IsOrientationPreserving (o'.prod q) p' g)
    (hfd : IsLocalDiffeomorph (I.prod K) J ∞ f) (hgd : IsLocalDiffeomorph (I.prod K) J ∞ g) :
    IsOrientationPreserving ((o.sum o').prod q) (p.sum p') (Manifold.sumProdMap f g) := by
  have hs : MDifferentiable (I.prod K) J (Manifold.sumProdMap f g) :=
    (Manifold.isLocalDiffeomorph_sumProdMap hfd hgd).mdifferentiable (by simp)
  rintro ⟨x | x, t⟩
  · exact PreservesOrientationAt.of_comp_right (f := Prod.map Sum.inl id) (x := (x, t))
      ((o.isOrientationPreserving_inl o').prodMap (isOrientationPreserving_id q)
        mdifferentiableAt_inl mdifferentiable_id (x, t))
      ((p.isOrientationPreserving_inl p').comp hf mdifferentiableAt_inl
        (hfd.mdifferentiable (by simp)) (x, t))
      (hs _) ((mdifferentiableAt_inl x).prodMap mdifferentiableAt_id)
  · exact PreservesOrientationAt.of_comp_right (f := Prod.map Sum.inr id) (x := (x, t))
      ((o.isOrientationPreserving_inr o').prodMap (isOrientationPreserving_id q)
        mdifferentiableAt_inr mdifferentiable_id (x, t))
      ((p.isOrientationPreserving_inr p').comp hg mdifferentiableAt_inr
        (hgd.mdifferentiable (by simp)) (x, t))
      (hs _) ((mdifferentiableAt_inr x).prodMap mdifferentiableAt_id)

end Canon

namespace Canon.Manifold.CollarGluing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold J ∞ Y]
  {Y' : Type*} [TopologicalSpace Y'] [ChartedSpace H Y'] [IsManifold J ∞ Y']
  {W₁ : Type*} [TopologicalSpace W₁] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W₁]
  [IsManifold (J.prod (𝓡∂ 1)) ∞ W₁]
  {W₂ : Type*} [TopologicalSpace W₂] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W₂]
  [IsManifold (J.prod (𝓡∂ 1)) ∞ W₂]
  {o₁ : ManifoldOrientation (J.prod (𝓡∂ 1)) W₁} {o₂ : ManifoldOrientation (J.prod (𝓡∂ 1)) W₂}
  {oC : ManifoldOrientation (J.prod (𝓡∂ 1)) (Y × EuclideanHalfSpace 1)}
  {oD : ManifoldOrientation (J.prod (𝓡∂ 1)) (Y' × EuclideanHalfSpace 1)}

/-- Reparametrising the seam preserves the orientations of the glued spaces. -/
theorem IsReparam.isOrientationPreserving_diffeomorph {G₀ : CollarGluing J Y' W₁ W₂}
    {G : CollarGluing J Y W₁ W₂} {e : Y' ≃ₘ^∞⟮J, J⟯ Y} (h : IsReparam G₀ G e)
    {a₁ : IsOrientationPreserving oD o₁ G₀.collar₁}
    {a₂ : IsOrientationReversing oD o₂ G₀.collar₂}
    {b₁ : IsOrientationPreserving oC o₁ G.collar₁}
    {b₂ : IsOrientationReversing oC o₂ G.collar₂} :
    IsOrientationPreserving (G₀.orientation a₁ a₂) (G.orientation b₁ b₂) h.diffeomorph := by
  refine G₀.isOrientationPreserving_of_away h.diffeomorph.isLocalDiffeomorph
    (fun w hw => ?_) fun w hw => ?_
  · exact (G.preservesOrientationAt_inl (w := w) fun ⟨y, hy⟩ =>
      hw ⟨e.symm y, by simpa [h.collar₁_eq] using hy⟩).congr (Eventually.of_forall fun _ => rfl)
  · exact (G.preservesOrientationAt_inr (w := w) fun ⟨y, hy⟩ =>
      hw ⟨e.symm y, by simpa [h.collar₂_eq] using hy⟩).congr (Eventually.of_forall fun _ => rfl)

variable {V₁ : Type*} [TopologicalSpace V₁] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) V₁]
  [IsManifold (J.prod (𝓡∂ 1)) ∞ V₁]
  {V₂ : Type*} [TopologicalSpace V₂] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) V₂]
  [IsManifold (J.prod (𝓡∂ 1)) ∞ V₂]
  {o₁' : ManifoldOrientation (J.prod (𝓡∂ 1)) V₁} {o₂' : ManifoldOrientation (J.prod (𝓡∂ 1)) V₂}
  {oS : ManifoldOrientation (J.prod (𝓡∂ 1)) ((Y ⊕ Y') × EuclideanHalfSpace 1)}

/-- The identification of a disjoint union of glued spaces with the glued disjoint union
preserves orientations. -/
theorem SumData.isOrientationPreserving_diffeomorph {G : CollarGluing J Y W₁ W₂}
    {G' : CollarGluing J Y' V₁ V₂} {S : CollarGluing J (Y ⊕ Y') (W₁ ⊕ V₁) (W₂ ⊕ V₂)}
    (h : SumData G G' S)
    {a₁ : IsOrientationPreserving oC o₁ G.collar₁}
    {a₂ : IsOrientationReversing oC o₂ G.collar₂}
    {b₁ : IsOrientationPreserving oD o₁' G'.collar₁}
    {b₂ : IsOrientationReversing oD o₂' G'.collar₂}
    {c₁ : IsOrientationPreserving oS (o₁.sum o₁') S.collar₁}
    {c₂ : IsOrientationReversing oS (o₂.sum o₂') S.collar₂} :
    IsOrientationPreserving ((G.orientation a₁ a₂).sum (G'.orientation b₁ b₂))
      (S.orientation c₁ c₂) h.diffeomorph := by
  refine .of_sum (h.diffeomorph.mdifferentiable (by simp)) ?_ ?_
  · refine G.isOrientationPreserving_of_away
      ((h.diffeomorph.isLocalDiffeomorph).comp isLocalDiffeomorph_inl)
      (fun w hw => ?_) fun w hw => ?_
    · have hw' : Sum.inl w ∈ S.away₁ := by
        rintro ⟨y, hy⟩
        replace hy := (h.collar₁_eq (y, 0)).symm.trans hy
        rcases y with y | y
        · exact hw ⟨y, Sum.inl_injective hy⟩
        · exact Sum.inr_ne_inl hy
      exact ((S.preservesOrientationAt_inl hw').comp (o₁.isOrientationPreserving_inl o₁' w)
        ((S.isLocalDiffeomorphAt_inl hw').mdifferentiableAt (by simp))
        (mdifferentiableAt_inl w)).congr (Eventually.of_forall fun _ => rfl)
    · have hw' : Sum.inl w ∈ S.away₂ := by
        rintro ⟨y, hy⟩
        replace hy := (h.collar₂_eq (y, 0)).symm.trans hy
        rcases y with y | y
        · exact hw ⟨y, Sum.inl_injective hy⟩
        · exact Sum.inr_ne_inl hy
      exact ((S.preservesOrientationAt_inr hw').comp (o₂.isOrientationPreserving_inl o₂' w)
        ((S.isLocalDiffeomorphAt_inr hw').mdifferentiableAt (by simp))
        (mdifferentiableAt_inl w)).congr (Eventually.of_forall fun _ => rfl)
  · refine G'.isOrientationPreserving_of_away
      ((h.diffeomorph.isLocalDiffeomorph).comp isLocalDiffeomorph_inr)
      (fun w hw => ?_) fun w hw => ?_
    · have hw' : Sum.inr w ∈ S.away₁ := by
        rintro ⟨y, hy⟩
        replace hy := (h.collar₁_eq (y, 0)).symm.trans hy
        rcases y with y | y
        · exact Sum.inl_ne_inr hy
        · exact hw ⟨y, Sum.inr_injective hy⟩
      exact ((S.preservesOrientationAt_inl hw').comp (o₁.isOrientationPreserving_inr o₁' w)
        ((S.isLocalDiffeomorphAt_inl hw').mdifferentiableAt (by simp))
        (mdifferentiableAt_inr w)).congr (Eventually.of_forall fun _ => rfl)
    · have hw' : Sum.inr w ∈ S.away₂ := by
        rintro ⟨y, hy⟩
        replace hy := (h.collar₂_eq (y, 0)).symm.trans hy
        rcases y with y | y
        · exact Sum.inl_ne_inr hy
        · exact hw ⟨y, Sum.inr_injective hy⟩
      exact ((S.preservesOrientationAt_inr hw').comp (o₂.isOrientationPreserving_inr o₂' w)
        ((S.isLocalDiffeomorphAt_inr hw').mdifferentiableAt (by simp))
        (mdifferentiableAt_inr w)).congr (Eventually.of_forall fun _ => rfl)

end Canon.Manifold.CollarGluing
