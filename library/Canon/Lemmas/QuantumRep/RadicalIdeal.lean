/-
The radical of the skein algebra of a surface is a two-sided ideal.
-/
import Canon.QuantumRep.OperatorSpace
import Canon.Lemmas.QuantumRep.Radical
import Canon.Lemmas.Skein.Algebra
import Canon.Lemmas.Skein.AlgebraMap
import Canon.Lemmas.Skein.Height
import Canon.Lemmas.Skein.ModuleLift
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.TwoSidedIdeal.Basic

/-!
# The radical of a skein algebra is a two-sided ideal

For an oriented surface `F`, the skein module of the thickened surface `F × ℝ` is an algebra
under stacking.  Its radical, the skeins that vanish in every embedding into `ℝ³` with anything
in the complement, is a two-sided ideal: an embedding of `F × ℝ` restricts to an embedding of
the lower (or upper) half, which is again a copy of `F × ℝ`, and the image of a framed link
placed in the other half is one more link of the complement.

## Main results

* `QuantumRep.unionRight_heights`: the pairing with a link outside an embedding, evaluated on
  two links at separated heights, is a pairing for the restricted embedding.
* `QuantumRep.mul_mem_radical_left`, `QuantumRep.mul_mem_radical_right`: the radical is stable
  under products with any skein, on either side.
* `QuantumRep.radicalIdeal`: the radical as a two-sided ideal of the skein algebra, and
  `QuantumRep.radicalQuotientMk`, the map onto the quotient algebra.
* `QuantumRep.map_mem_radical`: a smooth injective orientation-preserving map of oriented
  manifolds sends the radical into the radical.
* `QuantumRep.radicalQuotientMap`: the homomorphism of the quotient algebras induced by a smooth
  injective orientation-preserving map of oriented surfaces.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace QuantumRep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : Manifold.Orientation I F} {A : ℂˣ}
  [T2Space F]

/-- **Restriction to a slab of heights.**  Let `j` be a smooth injective orientation-preserving
map of the thickened surface `F × ℝ` into `ℝ³`, and `L'` a framed link of `ℝ³` outside its range.
Let `h` and `g` be smooth changes of heights with positive derivatives and disjoint ranges, and
`Z` a framed link of `F × ℝ`.  Then `j ∘ (id × h)` is again a smooth injective
orientation-preserving map, the framed link `L''` made of `j` applied to `Z` at the heights `g`
and of `L'` is outside its range, and the pairing of `j` and `L'` on a framed link made of `Z`
at the heights `g` and `L` at the heights `h` is the pairing of `j ∘ (id × h)` and `L''` on
`L`. -/
theorem unionRight_heights {j : F × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hj : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j) (hinj : Injective j)
    (ho : (Skein.thickenedOrientation o).Preserves (Manifold.Orientation.euclidean 3) j)
    {L' : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hdisj : Disjoint (range j) (L' : Set (EuclideanSpace ℝ (Fin 3))))
    {h g : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hhd : ∀ t, 0 < deriv h t) (hg : ContDiff ℝ ∞ g)
    (hgd : ∀ t, 0 < deriv g t) (hne : ∀ s t, h s ≠ g t)
    (Z : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    ∃ L'' : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      ContMDiff (I.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (j ∘ Prod.map (id : F → F) h) ∧
      Injective (j ∘ Prod.map (id : F → F) h) ∧
      (Skein.thickenedOrientation o).Preserves (Manifold.Orientation.euclidean 3)
        (j ∘ Prod.map (id : F → F) h) ∧
      Disjoint (range (j ∘ Prod.map (id : F → F) h)) (L'' : Set (EuclideanSpace ℝ (Fin 3))) ∧
      ∀ L K : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
        (K : Set (F × ℝ)) = Prod.map id g '' (Z : Set (F × ℝ)) ∪
          Prod.map id h '' (L : Set (F × ℝ)) →
        Skein.SkeinModule.unionRight (Skein.thickenedOrientation o)
            (Manifold.Orientation.euclidean 3) ℂ A j L'
            (Skein.SkeinModule.mk (Skein.thickenedOrientation o) ℂ A K) =
          Skein.SkeinModule.unionRight (Skein.thickenedOrientation o)
            (Manifold.Orientation.euclidean 3) ℂ A (j ∘ Prod.map (id : F → F) h) L''
            (Skein.SkeinModule.mk (Skein.thickenedOrientation o) ℂ A L) := by
  -- the two restricted maps
  have key : ∀ {k : ℝ → ℝ}, ContDiff ℝ ∞ k → (∀ t, 0 < deriv k t) →
      ContMDiff (I.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (j ∘ Prod.map (id : F → F) k) ∧
      Injective (j ∘ Prod.map (id : F → F) k) ∧
      (Skein.thickenedOrientation o).Preserves (Manifold.Orientation.euclidean 3)
        (j ∘ Prod.map (id : F → F) k) := by
    intro k hk hkd
    have hι : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ (Prod.map (id : F → F) k) :=
      Skein.Height.contMDiff_prodMap_id hk
    have hιo := Skein.thickenedOrientation_preserves_prodMap_id o
      (hk.differentiable (by simp)) hkd
    refine ⟨hj.comp hι, hinj.comp (injective_id.prodMap (Skein.Height.injective_of_deriv_pos hkd)),
      fun q => ?_⟩
    exact (ho _).comp (hιo q) ((hj _).mdifferentiableAt (by simp))
      ((hι q).mdifferentiableAt (by simp))
  obtain ⟨hjh, hinjh, hoh⟩ := key hh hhd
  obtain ⟨hjg, hinjg, hog⟩ := key hg hgd
  have hrange : ∀ k : ℝ → ℝ, range (j ∘ Prod.map (id : F → F) k) ⊆ range j :=
    fun k => range_comp_subset_range _ _
  -- the link of the complement
  have hdisjg : Disjoint (range (j ∘ Prod.map (id : F → F) g))
      (L' : Set (EuclideanSpace ℝ (Fin 3))) := hdisj.mono_left (hrange g)
  have hcoe : (((Z.map (j ∘ Prod.map (id : F → F) g)).union L' :
      Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3))) =
      (j ∘ Prod.map (id : F → F) g) '' (Z : Set (F × ℝ)) ∪ L' :=
    Skein.FramedLink.coe_map_union hjg hinjg hog Z hdisjg
  have hdisj'' : Disjoint (range (j ∘ Prod.map (id : F → F) h))
      (((Z.map (j ∘ Prod.map (id : F → F) g)).union L' :
        Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [hcoe]
    refine Disjoint.union_right ?_ (hdisj.mono_left (hrange h))
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, -, hq⟩
    exact hne p.2 q.2 (congrArg Prod.snd (hinj hq)).symm
  refine ⟨(Z.map (j ∘ Prod.map (id : F → F) g)).union L', hjh, hinjh, hoh, hdisj'',
    fun L K hK => ?_⟩
  rw [Skein.SkeinModule.unionRight_mk hj hinj ho hdisj,
    Skein.SkeinModule.unionRight_mk hjh hinjh hoh hdisj'']
  refine congrArg _ (Skein.FramedLink.ext ?_)
  rw [Skein.FramedLink.coe_map_union hj hinj ho K hdisj,
    Skein.FramedLink.coe_map_union hjh hinjh hoh L hdisj'', hcoe, hK, image_union, image_comp,
    image_comp]
  ac_rfl

/-- The radical of the skein algebra of a surface is stable under multiplication on the left by
the class of a framed link. -/
theorem mk_mul_mem_radical (Z : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ))
    {x : Skein.SkeinAlgebra o ℂ A} (hx : x ∈ radical (Skein.thickenedOrientation o) A) :
    Skein.SkeinModule.mk (Skein.thickenedOrientation o) ℂ A Z * x ∈
      radical (Skein.thickenedOrientation o) A := by
  rw [mem_radical_iff] at hx ⊢
  intro j L' hj hinj ho hdisj
  obtain ⟨L'', hj', hinj', ho', hdisj', hval⟩ := unionRight_heights (A := A) hj hinj ho hdisj
    Skein.Height.contDiff_down Skein.Height.deriv_down_pos Skein.Height.contDiff_up
    Skein.Height.deriv_up_pos (fun s t => (Skein.Height.up_ne_down t s).symm) Z
  have hcomp : (Skein.SkeinModule.unionRight (Skein.thickenedOrientation o)
      (Manifold.Orientation.euclidean 3) ℂ A j L').comp
      (Skein.SkeinAlgebra.mul o ℂ A (Skein.SkeinModule.mk (Skein.thickenedOrientation o) ℂ A Z)) =
      Skein.SkeinModule.unionRight (Skein.thickenedOrientation o)
        (Manifold.Orientation.euclidean 3) ℂ A (j ∘ Prod.map (id : F → F) Skein.Height.down)
        L'' := by
    refine Skein.SkeinModule.hom_ext _ ℂ A fun L => ?_
    rw [LinearMap.comp_apply, Skein.SkeinAlgebra.mul_apply, Skein.SkeinAlgebra.mk_mul_mk]
    exact hval L _ (Skein.FramedLink.coe_stack Z L)
  have := congrArg (fun f => f x) hcomp
  simp only [LinearMap.comp_apply, Skein.SkeinAlgebra.mul_apply] at this
  rw [this]
  exact hx _ L'' hj' hinj' ho' hdisj'

/-- The radical of the skein algebra of a surface is stable under multiplication on the right by
the class of a framed link. -/
theorem mul_mk_mem_radical (Z : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ))
    {x : Skein.SkeinAlgebra o ℂ A} (hx : x ∈ radical (Skein.thickenedOrientation o) A) :
    x * Skein.SkeinModule.mk (Skein.thickenedOrientation o) ℂ A Z ∈
      radical (Skein.thickenedOrientation o) A := by
  rw [mem_radical_iff] at hx ⊢
  intro j L' hj hinj ho hdisj
  obtain ⟨L'', hj', hinj', ho', hdisj', hval⟩ := unionRight_heights (A := A) hj hinj ho hdisj
    Skein.Height.contDiff_up Skein.Height.deriv_up_pos Skein.Height.contDiff_down
    Skein.Height.deriv_down_pos Skein.Height.up_ne_down Z
  have hcomp : (Skein.SkeinModule.unionRight (Skein.thickenedOrientation o)
      (Manifold.Orientation.euclidean 3) ℂ A j L').comp
      ((Skein.SkeinAlgebra.mul o ℂ A).flip
        (Skein.SkeinModule.mk (Skein.thickenedOrientation o) ℂ A Z)) =
      Skein.SkeinModule.unionRight (Skein.thickenedOrientation o)
        (Manifold.Orientation.euclidean 3) ℂ A (j ∘ Prod.map (id : F → F) Skein.Height.up)
        L'' := by
    refine Skein.SkeinModule.hom_ext _ ℂ A fun L => ?_
    rw [LinearMap.comp_apply, LinearMap.flip_apply, Skein.SkeinAlgebra.mul_apply,
      Skein.SkeinAlgebra.mk_mul_mk]
    refine hval L _ ?_
    rw [Skein.FramedLink.coe_stack, Set.union_comm]
  have := congrArg (fun f => f x) hcomp
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, Skein.SkeinAlgebra.mul_apply] at this
  rw [this]
  exact hx _ L'' hj' hinj' ho' hdisj'

/-- **The radical is a left ideal.**  The product of any skein with a skein of the radical is in
the radical. -/
theorem mul_mem_radical_left (y : Skein.SkeinAlgebra o ℂ A) {x : Skein.SkeinAlgebra o ℂ A}
    (hx : x ∈ radical (Skein.thickenedOrientation o) A) :
    y * x ∈ radical (Skein.thickenedOrientation o) A := by
  induction y using Skein.SkeinModule.induction_on with
  | hmk Z => exact mk_mul_mem_radical Z hx
  | hadd y₁ y₂ h₁ h₂ =>
    rw [add_mul]
    exact Submodule.add_mem _ h₁ h₂
  | hsmul r y h =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ r h

/-- **The radical is a right ideal.**  The product of a skein of the radical with any skein is in
the radical. -/
theorem mul_mem_radical_right (y : Skein.SkeinAlgebra o ℂ A) {x : Skein.SkeinAlgebra o ℂ A}
    (hx : x ∈ radical (Skein.thickenedOrientation o) A) :
    x * y ∈ radical (Skein.thickenedOrientation o) A := by
  induction y using Skein.SkeinModule.induction_on with
  | hmk Z => exact mul_mk_mem_radical Z hx
  | hadd y₁ y₂ h₁ h₂ =>
    rw [mul_add]
    exact Submodule.add_mem _ h₁ h₂
  | hsmul r y h =>
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ r h

/-! ### The quotient algebra -/

variable (o A) in
/-- The radical of the skein algebra of an oriented surface, as a two-sided ideal. -/
def radicalIdeal : TwoSidedIdeal (Skein.SkeinAlgebra o ℂ A) :=
  TwoSidedIdeal.mk' (radical (Skein.thickenedOrientation o) A : Set (Skein.SkeinAlgebra o ℂ A))
    (Submodule.zero_mem _) (fun hx hy => Submodule.add_mem _ hx hy)
    (fun hx => Submodule.neg_mem _ hx) (fun hy => mul_mem_radical_left _ hy)
    (fun hx => mul_mem_radical_right _ hx)

/-- The two-sided ideal `QuantumRep.radicalIdeal` has the elements of the radical. -/
theorem mem_radicalIdeal {x : Skein.SkeinAlgebra o ℂ A} :
    x ∈ radicalIdeal o A ↔ x ∈ radical (Skein.thickenedOrientation o) A :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x

variable (o A) in
/-- The homomorphism of the skein algebra of an oriented surface onto its quotient by the
radical. -/
def radicalQuotientMk :
    Skein.SkeinAlgebra o ℂ A →ₐ[ℂ] (radicalIdeal o A).ringCon.Quotient :=
  (radicalIdeal o A).ringCon.mkₐ ℂ

/-- Two skeins have the same class in the quotient by the radical exactly when their difference
lies in the radical. -/
theorem radicalQuotientMk_eq_iff {x y : Skein.SkeinAlgebra o ℂ A} :
    radicalQuotientMk o A x = radicalQuotientMk o A y ↔
      x - y ∈ radical (Skein.thickenedOrientation o) A := by
  rw [← mem_radicalIdeal, ← TwoSidedIdeal.rel_iff]
  exact RingCon.eq _

variable (o A) in
/-- Every element of the quotient by the radical is the class of a skein. -/
theorem radicalQuotientMk_surjective : Surjective (radicalQuotientMk o A) :=
  RingCon.mkₐ_surjective _

end QuantumRep

namespace QuantumRep

/-! ### Functoriality of the radical -/

section Functoriality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'} {A : ℂˣ}
  [T2Space M']

/-- **The radical is functorial.**  The homomorphism of skein modules induced by a smooth
injective orientation-preserving map `g : M → M'` sends the radical of `M` into the radical of
`M'`: an embedding of `M'` into `ℝ³` composed with `g` is an embedding of `M`, and a link outside
the range of the first is outside the range of the composite. -/
theorem map_mem_radical {g : M → M'} (hg : ContMDiff I I' ∞ g) (hginj : Injective g)
    (hgo : o.Preserves o' g) {x : Skein.SkeinModule o ℂ A} (hx : x ∈ radical o A) :
    Skein.SkeinModule.map o o' ℂ A g x ∈ radical o' A := by
  rw [mem_radical_iff] at hx ⊢
  intro j L' hj hinj ho hdisj
  have hjg : ContMDiff I (𝓡 3) ∞ (j ∘ g) := hj.comp hg
  have hjgo : o.Preserves (Manifold.Orientation.euclidean 3) (j ∘ g) := fun p =>
    (ho (g p)).comp (hgo p) ((hj _).mdifferentiableAt (by simp))
      ((hg p).mdifferentiableAt (by simp))
  have hdisj' : Disjoint (range (j ∘ g)) (L' : Set (EuclideanSpace ℝ (Fin 3))) :=
    hdisj.mono_left (range_comp_subset_range _ _)
  have hcomp : (Skein.SkeinModule.unionRight o' (Manifold.Orientation.euclidean 3) ℂ A j L').comp
      (Skein.SkeinModule.map o o' ℂ A g) =
      Skein.SkeinModule.unionRight o (Manifold.Orientation.euclidean 3) ℂ A (j ∘ g) L' := by
    refine Skein.SkeinModule.hom_ext _ ℂ A fun L => ?_
    rw [LinearMap.comp_apply, Skein.SkeinModule.map_mk hg hginj hgo,
      Skein.SkeinModule.unionRight_mk hj hinj ho hdisj,
      Skein.SkeinModule.unionRight_mk hjg (hinj.comp hginj) hjgo hdisj',
      Skein.FramedLink.map_map (Skein.FramedLink.coe_map hg hginj hgo L)]
  have := congrArg (fun f => f x) hcomp
  simp only [LinearMap.comp_apply] at this
  rw [this]
  exact hx _ L' hjg (hinj.comp hginj) hjgo hdisj'

end Functoriality

section QuotientMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F' : Type*} [TopologicalSpace F'] [ChartedSpace H' F'] [IsManifold I' ∞ F']
  [T2Space F']
  {o : Manifold.Orientation I F} {o' : Manifold.Orientation I' F'} {A : ℂˣ} {f : F → F'}

/-- The homomorphism of skein algebras induced by a smooth injective orientation-preserving map
of oriented surfaces sends the radical into the radical. -/
theorem mapAlgHom_mem_radical (hf : ContMDiff I I' ∞ f) (hinj : Injective f)
    (ho : o.Preserves o' f) {x : Skein.SkeinAlgebra o ℂ A}
    (hx : x ∈ radical (Skein.thickenedOrientation o) A) :
    Skein.SkeinAlgebra.mapAlgHom (R := ℂ) (A := A) hf hinj ho x ∈
      radical (Skein.thickenedOrientation o') A :=
  map_mem_radical (Skein.contMDiff_prodMap_id hf) (hinj.prodMap injective_id)
    (Skein.preserves_prodMap_id_of_contMDiff hf ho) hx

/-- The homomorphism of the quotients of the skein algebras by their radicals induced by a
smooth injective orientation-preserving map of oriented surfaces. -/
def radicalQuotientMap (hf : ContMDiff I I' ∞ f) (hinj : Injective f) (ho : o.Preserves o' f) :
    (radicalIdeal o A).ringCon.Quotient →ₐ[ℂ] (radicalIdeal o' A).ringCon.Quotient :=
  (radicalIdeal o A).ringCon.liftₐ
    ((radicalQuotientMk o' A).comp (Skein.SkeinAlgebra.mapAlgHom (R := ℂ) (A := A) hf hinj ho))
    (fun x y hxy => by
      rw [TwoSidedIdeal.rel_iff, mem_radicalIdeal] at hxy
      change radicalQuotientMk o' A (Skein.SkeinAlgebra.mapAlgHom hf hinj ho x) =
        radicalQuotientMk o' A (Skein.SkeinAlgebra.mapAlgHom hf hinj ho y)
      rw [radicalQuotientMk_eq_iff, ← map_sub]
      exact mapAlgHom_mem_radical hf hinj ho hxy)

/-- The induced homomorphism of the quotients sends the class of a skein to the class of its
image. -/
theorem radicalQuotientMap_mk (hf : ContMDiff I I' ∞ f) (hinj : Injective f)
    (ho : o.Preserves o' f) (x : Skein.SkeinAlgebra o ℂ A) :
    radicalQuotientMap hf hinj ho (radicalQuotientMk o A x) =
      radicalQuotientMk o' A (Skein.SkeinAlgebra.mapAlgHom (R := ℂ) (A := A) hf hinj ho x) :=
  rfl

end QuotientMap

end QuantumRep
