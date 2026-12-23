/-
Every diagram on a disjoint union comes from diagrams on the parts.
-/
import Canon.Lemmas.QuantisationTheory.BlobPair.Injective
import Canon.Lemmas.QuantisationTheory.BlobPair.Split

/-!
# The disjoint union of blob diagrams is an isomorphism over a field

A blob on a disjoint union lies in one part, and a decomposition of the union splits.  With
coefficients in a field a combination of fields whose slices satisfy the relations of the first
part and whose other slices satisfy those of the second is a sum of products of combinations that
do, so every diagram on the union is a sum of disjoint unions of diagrams.

## Main results

* `QuantisationTheory.BlobPair.exists_lift_of_slices`: combinations with slices in two subspaces.
* `QuantisationTheory.BlobPair.blobUnion_bijective`: the disjoint union is bijective in each degree.
-/

open Set CategoryTheory MonoidalCategory BlobComplex BlobComplex.SystemOfFields
  BlobComplex.SystemOfFields.LocalRelations BlobComplex.SignedComplex TensorProduct

universe w

noncomputable section

namespace QuantisationTheory.BlobPair

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [Field K]

/-- The combination on the second part at a field on the first. -/
def coslice {k : ℕ} {X Y : Manifold k} (a : S.Field X) :
    S.LinearFields K (X.sum Y) →ₗ[K] S.LinearFields K Y :=
  Finsupp.lcomapDomain (fun b => S.sumEquiv X Y (a, b))
    fun _ _ h => (Prod.ext_iff.1 ((S.sumEquiv X Y).injective h)).2

theorem coslice_apply {k : ℕ} {X Y : Manifold k} (a : S.Field X) (b : S.Field Y)
    (y : S.LinearFields K (X.sum Y)) : coslice a y b = y (S.sumEquiv X Y (a, b)) :=
  rfl

theorem slice_apply {k : ℕ} {X Y : Manifold k} (a : S.Field X) (b : S.Field Y)
    (y : S.LinearFields K (X.sum Y)) : S.slice K b y a = y (S.sumEquiv X Y (a, b)) :=
  rfl

/-- A projection onto a subspace, extended to the whole space. -/
theorem exists_projection {M : Type w} [AddCommGroup M] [Module K M] (W : Submodule K M) :
    ∃ π : M →ₗ[K] ↥W, ∀ x : ↥W, π x.1 = x := by
  obtain ⟨π, hπ⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  exact ⟨π, fun x => LinearMap.congr_fun hπ x⟩

/-- A combination whose slices lie in `W₁` and whose other slices lie in `W₂` is the product of a
tensor in `W₁ ⊗ W₂`. -/
theorem exists_lift_of_slices {k : ℕ} {X Y : Manifold k} {W₁ : Submodule K (S.LinearFields K X)}
    {W₂ : Submodule K (S.LinearFields K Y)} {y : S.LinearFields K (X.sum Y)}
    (h₁ : ∀ b, S.slice K b y ∈ W₁) (h₂ : ∀ a, coslice a y ∈ W₂) :
    ∃ t : ↥W₁ ⊗[K] ↥W₂,
      TensorProduct.lift ((pairFields X Y).compl₁₂ W₁.subtype W₂.subtype) t = y := by
  obtain ⟨π₁, hπ₁⟩ := exists_projection W₁
  obtain ⟨π₂, hπ₂⟩ := exists_projection W₂
  obtain ⟨t, ht⟩ : ∃ t : S.LinearFields K X ⊗[K] S.LinearFields K Y,
      TensorProduct.lift (pairFields X Y) t = y :=
    ⟨((finsuppTensorFinsupp' K (S.Field X) (S.Field Y)).trans
      (Finsupp.domLCongr (S.sumEquiv X Y))).symm y, by
      have e : TensorProduct.lift (pairFields (S := S) (K := K) X Y) =
          ((finsuppTensorFinsupp' K (S.Field X) (S.Field Y)).trans
            (Finsupp.domLCongr (S.sumEquiv X Y))).toLinearMap :=
        TensorProduct.ext' fun a b => rfl
      rw [e, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]⟩
  refine ⟨TensorProduct.map π₁ π₂ t, ?_⟩
  let p₁ := TensorProduct.map (W₁.subtype ∘ₗ π₁) (LinearMap.id (M := S.LinearFields K Y)) t
  have hs : ∀ b, S.slice K b (TensorProduct.lift (pairFields X Y) p₁) =
      (W₁.subtype ∘ₗ π₁) (S.slice K b (TensorProduct.lift (pairFields X Y) t)) := fun b => by
    suffices h : S.slice K b ∘ₗ TensorProduct.lift (pairFields X Y) ∘ₗ
        TensorProduct.map (W₁.subtype ∘ₗ π₁) (LinearMap.id (M := S.LinearFields K Y)) =
        (W₁.subtype ∘ₗ π₁) ∘ₗ S.slice K b ∘ₗ TensorProduct.lift (pairFields X Y) from
      LinearMap.congr_fun h t
    have hsp : ∀ u (v : S.LinearFields K Y), S.slice K b (pairFields X Y u v) = v b • u :=
      fun u v => Finsupp.ext fun a => by
        rw [slice_apply, pairFields_apply, Finsupp.smul_apply, smul_eq_mul, mul_comm]
    refine TensorProduct.ext' fun u v => ?_
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.lift.tmul,
      LinearMap.id_apply, hsp, map_smul]
  have hp₁ : TensorProduct.lift (pairFields X Y) p₁ = y := by
    refine Finsupp.ext fun v => ?_
    obtain ⟨⟨a, b⟩, rfl⟩ := (S.sumEquiv X Y).surjective v
    rw [← slice_apply, ← slice_apply, hs, ht, LinearMap.comp_apply,
      show π₁ (S.slice K b y) = _ from hπ₁ ⟨_, h₁ b⟩]
    rfl
  have hc : ∀ a, coslice a (TensorProduct.lift (pairFields X Y)
      (TensorProduct.map (LinearMap.id (M := S.LinearFields K X)) (W₂.subtype ∘ₗ π₂) p₁)) =
      (W₂.subtype ∘ₗ π₂) (coslice a (TensorProduct.lift (pairFields X Y) p₁)) := fun a => by
    suffices h : coslice a ∘ₗ TensorProduct.lift (pairFields X Y) ∘ₗ
        TensorProduct.map (LinearMap.id (M := S.LinearFields K X)) (W₂.subtype ∘ₗ π₂) =
        (W₂.subtype ∘ₗ π₂) ∘ₗ coslice a ∘ₗ TensorProduct.lift (pairFields X Y) from
      LinearMap.congr_fun h p₁
    have hsp : ∀ (u : S.LinearFields K X) v, coslice a (pairFields X Y u v) = u a • v :=
      fun u v => Finsupp.ext fun b => by
        rw [coslice_apply, pairFields_apply, Finsupp.smul_apply, smul_eq_mul]
    refine TensorProduct.ext' fun u v => ?_
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.lift.tmul,
      LinearMap.id_apply, hsp, map_smul]
  have hp₂ : TensorProduct.lift (pairFields X Y)
      (TensorProduct.map (LinearMap.id (M := S.LinearFields K X)) (W₂.subtype ∘ₗ π₂) p₁) = y := by
    refine Finsupp.ext fun v => ?_
    obtain ⟨⟨a, b⟩, rfl⟩ := (S.sumEquiv X Y).surjective v
    rw [← coslice_apply, ← coslice_apply, hc, hp₁, LinearMap.comp_apply,
      show π₂ (coslice a y) = _ from hπ₂ ⟨_, h₂ a⟩]
    rfl
  refine Eq.trans ?_ hp₂
  suffices h : TensorProduct.lift ((pairFields (S := S) (K := K) X Y).compl₁₂ W₁.subtype W₂.subtype)
      ∘ₗ TensorProduct.map π₁ π₂ = TensorProduct.lift (pairFields X Y) ∘ₗ
        TensorProduct.map (LinearMap.id (M := S.LinearFields K X)) (W₂.subtype ∘ₗ π₂) ∘ₗ
          TensorProduct.map (W₁.subtype ∘ₗ π₁) (LinearMap.id (M := S.LinearFields K Y)) from
    LinearMap.congr_fun h t
  exact TensorProduct.ext' fun u v => rfl

variable (U : S.LocalRelations K)

local instance {M : Manifold (n + 1)} (V : ∀ m, (Fin m → GluedBlob M) →
    Submodule K (S.LinearFields K M)) (m : ℕ) : AddCommGroup (Diagrams V m) :=
  @DirectSum.instAddCommGroup (Fin m → GluedBlob M) (fun B => ↥(V m B)) fun B =>
    (V m B).addCommGroup

/-- The fields that may be used on one part: they glue to the boundary value, and the twigs in
that part carry relations. -/
theorem exists_part_submodule {A B T X X₁ X₂ : Manifold (n + 1)} {φ : A.sum B ≃ₜ T}
    {ψ : X₁.sum X₂ ≃ₜ X} {h : GluingSequence X T} {h₁ : GluingSequence X₁ A}
    {h₂ : GluingSequence X₂ B} (H : Splits S φ ψ h h₁ h₂) (c : S.Field A.boundary) {m i : ℕ}
    {C : Fin m → GluedBlob T} (hC : Function.Injective C) (f : Fin i → Fin m)
    (hf : Function.Injective f)
    (hside : ∀ l, blobSupport (C (f l)) ⊆ range fun a : A => φ (Sum.inl a))
    (hrest : ∀ l, l ∉ range f → blobSupport (C l) ⊆ range fun b : B => φ (Sum.inr b))
    {y : S.LinearFields K X} (hh : IsGluedCompatible h C)
    (htwig : ∀ l, IsTwigBlob (fun j => blobSupport (C j)) l →
      ∃ (Z P R : Manifold (n + 1)) (d₁ : GluingSequence X Z) (d₂ : GluingSequence Z T)
        (e : P.sum R ≃ₜ Z) (hP : P.IsBall), IsGluedBlobAt h (C l) d₁ d₂ e ∧
          S.glueLinear K d₁ y ∈ S.restrictionMem K U.rel hP e) :
    ∃ (D : Fin i → GluedBlob A) (W : Submodule K (S.LinearFields K X₁)),
      (∀ l, C (f l) = pushBlob ⟨fun a => φ (Sum.inl a), φ.continuous.comp continuous_inl⟩ (D l)) ∧
      (∀ u ∈ W, S.glueLinear K h₁ u ∈ U.gluedBlobLabels A c D) ∧
      ∀ b, (∀ a, y (S.map ψ (S.sumEquiv X₁ X₂ (a, b))) ≠ 0 →
          (S.glueAlong h₂ b).isSome ∧ ∃ q, S.glueAlong h₁ a = some q ∧ S.bd q = c) →
        S.slice K b (S.mapLinear K ψ.symm y) ∈ W := by
  let ι : C(A, T) := ⟨fun a => φ (Sum.inl a), φ.continuous.comp continuous_inl⟩
  have hι : Function.Injective ι := φ.injective.comp Sum.inl_injective
  have hex : ∀ l, ∃ (D : GluedBlob A) (Z₁ P R₁ : Manifold (n + 1)) (a₁ : GluingSequence X₁ Z₁)
      (b₁ : GluingSequence Z₁ A) (e₁ : P.sum R₁ ≃ₜ Z₁) (hP : P.IsBall),
      C (f l) = pushBlob ι D ∧ IsGluedBlobAt h₁ D a₁ b₁ e₁ ∧
      (IsTwigBlob (fun j => blobSupport (C j)) (f l) → ∀ b, (S.glueAlong h₂ b).isSome →
        S.glueLinear K a₁ (S.slice K b (S.mapLinear K ψ.symm y)) ∈
          S.restrictionMem K U.rel hP e₁) := fun l => by
    by_cases ht : IsTwigBlob (fun j => blobSupport (C j)) (f l)
    · obtain ⟨Z, P, R, d₁, d₂, e, hP, hat, hmem⟩ := htwig (f l) ht
      obtain ⟨D, Z₁, R₁, a₁, b₁, e₁, hD, hat₁, hrel⟩ :=
        H.exists_blob (U := U.rel) hat (hside l)
      exact ⟨D, Z₁, P, R₁, a₁, b₁, e₁, hP, hD, hat₁, fun _ => hrel hP y hmem⟩
    · obtain ⟨Z, P, R, d₁, d₂, e, hat⟩ := hh (f l)
      obtain ⟨D, Z₁, R₁, a₁, b₁, e₁, hD, hat₁, -⟩ := H.exists_blob (U := U.rel) hat (hside l)
      exact ⟨D, Z₁, P, R₁, a₁, b₁, e₁, hat.2.1, hD, hat₁, fun h => absurd h ht⟩
  choose D Z₁ P R₁ a₁ b₁ e₁ hP hD hat hrel using hex
  let W : Submodule K (S.LinearFields K X₁) :=
    Finsupp.supported K K {a | ∃ q, S.glueAlong h₁ a = some q ∧ S.bd q = c} ⊓
      ⨅ l : {l : Fin i // IsTwigBlob (fun j => blobSupport (C j)) (f l)},
        (S.restrictionMem K U.rel (hP l) (e₁ l)).comap (S.glueLinear K (a₁ l))
  refine ⟨D, W, hD, fun u hu => ?_, fun b hb => ?_⟩
  · obtain ⟨husupp, hurel⟩ := hu
    refine Submodule.subset_span ⟨fun q hq => ?_, fun l l' e => hf (hC ?_), X₁, h₁, u,
      fun l => ⟨_, _, _, _, _, _, hat l⟩, fun a ha => ?_, rfl, fun l hl => ?_⟩
    · obtain ⟨a, ha, hq⟩ := S.exists_of_mem_support_glueLinear K hq
      obtain ⟨q', hq', hbd⟩ := husupp ha
      obtain rfl := Option.some.inj (hq.symm.trans hq')
      exact hbd
    · rw [hD l, hD l', e]
    · obtain ⟨q, hq, -⟩ := husupp ha
      exact Option.isSome_iff_exists.2 ⟨q, hq⟩
    · refine ⟨_, _, _, _, _, _, hP l, hat l, ?_⟩
      refine Submodule.mem_comap.1 ((Submodule.mem_iInf _).1 hurel ⟨l, fun j hj => ?_⟩)
      by_cases hjf : j ∈ range f
      · obtain ⟨j, rfl⟩ := hjf
        dsimp only at hj
        rw [hD j, hD l, blobSupport_pushBlob, blobSupport_pushBlob] at hj
        exact hl j ⟨(image_subset_image_iff hι).1 hj.1,
          fun h => hj.2 (image_mono h)⟩
      · obtain ⟨Z, Q, R, d₁, d₂, e, hat'⟩ := hh j
        obtain ⟨q, -⟩ := hat'.2.1.exists_notMem_boundary
        have hne : d₂.proj (e (Sum.inl q)) ∈ blobSupport (C j) :=
          hat'.blobSupport_eq.symm.subset (mem_range_self q)
        obtain ⟨b, hb⟩ := hrest j hjf hne
        obtain ⟨a, ha⟩ := hside l (hj.1 hne)
        exact Sum.inl_ne_inr (φ.injective (ha.trans hb.symm))
  · by_cases h0 : S.slice K b (S.mapLinear K ψ.symm y) = 0
    · rw [h0]
      exact zero_mem _
    have hval : ∀ a, S.slice K b (S.mapLinear K ψ.symm y) a =
        y (S.map ψ (S.sumEquiv X₁ X₂ (a, b))) := fun a => by
      rw [slice_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_equiv_apply, map_symm_symm]
    obtain ⟨a₀, ha₀⟩ := Finsupp.support_nonempty_iff.2 h0
    have hbs := (hb a₀ (hval a₀ ▸ Finsupp.mem_support_iff.1 ha₀)).1
    refine ⟨fun a ha => (hb a (hval a ▸ Finsupp.mem_support_iff.1 ha)).2, ?_⟩
    exact (Submodule.mem_iInf _).2 fun l => Submodule.mem_comap.2 (hrel l.1 l.2 b hbs)

/-- The blob of a ball on a disjoint union lies in one part. -/
theorem subset_inl_or_inr {P Q M₀ : Manifold (n + 1)} {h : GluingSequence M₀ (P.sum Q)}
    {C : GluedBlob (P.sum Q)} {Z A R : Manifold (n + 1)} {d₁ : GluingSequence M₀ Z}
    {d₂ : GluingSequence Z (P.sum Q)} {e : A.sum R ≃ₜ Z} (hat : IsGluedBlobAt h C d₁ d₂ e) :
    blobSupport C ⊆ range (Sum.inl : P → P.sum Q) ∨
      blobSupport C ⊆ range (Sum.inr : Q → P.sum Q) := by
  rw [hat.blobSupport_eq]
  let F : A → P.sum Q := fun p => d₂.proj (e (Sum.inl p))
  have hF : Continuous F := d₂.proj.continuous.comp (e.continuous.comp continuous_inl)
  have := hat.2.1.preconnectedSpace
  rcases (F ⁻¹' range (Sum.inl : P → P.sum Q)).eq_empty_or_nonempty with he | ⟨p, hp⟩
  · refine Or.inr (range_subset_iff.2 fun p => ?_)
    rcases hu : F p with u | u
    · exact absurd (show p ∈ F ⁻¹' range (Sum.inl : P → P.sum Q) from ⟨u, hu.symm⟩)
        (he ▸ notMem_empty p)
    · exact ⟨u, hu.symm⟩
  · refine Or.inl (range_subset_iff.2 fun q => ?_)
    have huniv := (IsClopen.preimage (⟨isClosed_range_inl, isOpen_range_inl⟩ :
      IsClopen (range (Sum.inl : P → P.sum Q))) hF).eq_univ ⟨p, hp⟩
    exact (huniv.symm ▸ mem_univ q : q ∈ F ⁻¹' range (Sum.inl : P → P.sum Q))

/-- The terms of a combination that glue to a boundary value of a disjoint union glue in both
parts, to its two halves. -/
theorem exists_glue_of_splits {P Q M₀ X₁ X₂ : Manifold (n + 1)} {cP : S.Field P.boundary}
    {cQ : S.Field Q.boundary} {ψ : X₁.sum X₂ ≃ₜ M₀} {h : GluingSequence M₀ (P.sum Q)}
    {h₁ : GluingSequence X₁ P} {h₂ : GluingSequence X₂ Q}
    (H : Splits S (Homeomorph.refl (P.sum Q)) ψ h h₁ h₂) {y : S.LinearFields K M₀}
    (hy : ∀ a ∈ y.support, (S.glueAlong h a).isSome)
    (hc : S.glueLinear K h y ∈ S.withBoundary K (P.sum Q) (sumBoundary cP cQ))
    {a : S.Field X₁} {b : S.Field X₂} (hab : y (S.map ψ (S.sumEquiv X₁ X₂ (a, b))) ≠ 0) :
    (∃ q, S.glueAlong h₁ a = some q ∧ S.bd q = cP) ∧
      ∃ r, S.glueAlong h₂ b = some r ∧ S.bd r = cQ := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hy _ (Finsupp.mem_support_iff.2 hab))
  have hbd : S.bd v = sumBoundary cP cQ := hc (Finsupp.mem_support_iff.2 (by
    rw [S.glueLinear_apply_of_eq_some h y hv]
    exact hab))
  rw [H.glue, Option.bind_eq_some_iff] at hv
  obtain ⟨q, hq, hv⟩ := hv
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 hv
  rw [S.map_refl, S.bd_sumEquiv, (S.map _).injective.eq_iff,
    (S.sumEquiv _ _).injective.eq_iff, Prod.mk.injEq] at hbd
  exact ⟨⟨q, hq, hbd.1⟩, r, hr, hbd.2⟩

/-- Gluing a product along a split decomposition glues each part. -/
theorem glueLinear_pairFields_of_splits {P Q M₀ X₁ X₂ : Manifold (n + 1)}
    {ψ : X₁.sum X₂ ≃ₜ M₀} {h : GluingSequence M₀ (P.sum Q)} {h₁ : GluingSequence X₁ P}
    {h₂ : GluingSequence X₂ Q} (H : Splits S (Homeomorph.refl (P.sum Q)) ψ h h₁ h₂)
    (u : S.LinearFields K X₁) (v : S.LinearFields K X₂) :
    S.glueLinear K h (S.mapLinear K ψ (pairFields X₁ X₂ u v)) =
      pairFields P Q (S.glueLinear K h₁ u) (S.glueLinear K h₂ v) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u u' hu hu' => simp only [map_add, LinearMap.add_apply, hu, hu']
  | single a r =>
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v v' hv hv' => simp only [map_add, hv, hv']
    | single b s =>
      simp only [pairFields_single, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
        glueLinear, Finsupp.linearCombination_single, H.glue, S.map_refl]
      cases S.glueAlong h₁ a <;> cases S.glueAlong h₂ b <;>
        simp [pairFields_single, Finsupp.smul_single]

/-- A pair of labels of the parts gives a chain in the image, in every order of the blobs. -/
theorem exists_gen_pairFields {P Q : Manifold (n + 1)} {cP : S.Field P.boundary}
    {cQ : S.Field Q.boundary} {i j m : ℕ} (hij : i + j = m) {B : Fin i → GluedBlob P}
    {D : Fin j → GluedBlob Q} {C : Fin m → GluedBlob (P.sum Q)} (τ : Equiv.Perm (Fin m))
    (hCτ : C ∘ τ = appendTuple (pushBlob (⟨Sum.inl, continuous_inl⟩ : C(P, P.sum Q)))
      (pushBlob (⟨Sum.inr, continuous_inr⟩ : C(Q, P.sum Q))) hij B D)
    {u : S.LinearFields K P} {v : S.LinearFields K Q} (hu : u ∈ U.gluedBlobLabels P cP B)
    (hv : v ∈ U.gluedBlobLabels Q cQ D) :
    pairFields P Q u v ∈ U.gluedBlobLabels (P.sum Q) (sumBoundary cP cQ) C ∧
      gen (fun _ B => U.gluedBlobLabels (P.sum Q) (sumBoundary cP cQ) B)
          (fun B σ => U.gluedBlobLabels_comp_perm (P.sum Q) (sumBoundary cP cQ) B σ)
          C (pairFields P Q u v) ∈
        LinearMap.range ((U.blobUnion cP cQ).f m).hom := by
  refine ⟨(U.gluedBlobLabels_comp_perm _ _ C τ).le
    (hCτ.symm ▸ mem_appendTuple _ _ (pairFields P Q) U.pairFields_mem_append hij hu hv), ?_⟩
  have hgen := U.blobUnion_gen (cP := cP) (cQ := cQ) hij hu hv
  rw [← hCτ] at hgen
  erw [gen_comp_perm] at hgen
  have hmem := LinearMap.mem_range.2 ⟨_, hgen⟩
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with e | e
  · rw [e, Units.val_one, one_smul] at hmem
    exact hmem
  · rw [e, Units.val_neg, Units.val_one, neg_smul, one_smul] at hmem
    exact neg_mem_iff.1 hmem

/-- Every combination of fields of a diagram on a disjoint union gives a chain in the image. -/
theorem gen_mem_range_blobUnion {P Q : Manifold (n + 1)} (cP : S.Field P.boundary)
    (cQ : S.Field Q.boundary) {m : ℕ} {C : Fin m → GluedBlob (P.sum Q)}
    {x : S.LinearFields K (P.sum Q)}
    (hx : x ∈ U.gluedBlobLabels (P.sum Q) (sumBoundary cP cQ) C) :
    gen (fun _ B => U.gluedBlobLabels (P.sum Q) (sumBoundary cP cQ) B)
        (fun B σ => U.gluedBlobLabels_comp_perm (P.sum Q) (sumBoundary cP cQ) B σ) C x ∈
      LinearMap.range ((U.blobUnion cP cQ).f m).hom := by
  classical
  let V : ∀ m, (Fin m → GluedBlob (P.sum Q)) → Submodule K (S.LinearFields K (P.sum Q)) :=
    fun _ B => U.gluedBlobLabels (P.sum Q) (sumBoundary cP cQ) B
  have hperm : ∀ {m} (B : Fin m → GluedBlob (P.sum Q)) (σ : Equiv.Perm (Fin m)),
      V m (B ∘ σ) = V m B := fun B σ => U.gluedBlobLabels_comp_perm _ _ B σ
  let γ : ↥(V m C) →ₗ[K] Chains V hperm m :=
    (orderRelations V hperm m).mkQ ∘ₗ DirectSum.lof K _ (fun B => ↥(V m B)) C
  have hγ : ∀ z, gen V hperm C z.1 = γ z := fun z => gen_eq V hperm C z
  let T := Submodule.map (V m C).subtype
    ((LinearMap.range ((U.blobUnion cP cQ).f m).hom).comap γ)
  suffices hle : V m C ≤ T by
    obtain ⟨z, hz, rfl⟩ := hle hx
    exact (hγ z).symm ▸ hz
  refine Submodule.span_le.2 ?_
  rintro x ⟨hxc, hC, M₀, h, y, hh, hy, hxy, htwig⟩
  -- each blob lies in one part
  have hside : ∀ l, blobSupport (C l) ⊆ range (Sum.inl : P → P.sum Q) ∨
      blobSupport (C l) ⊆ range (Sum.inr : Q → P.sum Q) := fun l => by
    obtain ⟨Z, A, R, d₁, d₂, e, hat⟩ := hh l
    exact subset_inl_or_inr hat
  -- the order with the blobs of `P` in front
  let isL : Fin m → Prop := fun l => blobSupport (C l) ⊆ range (Sum.inl : P → P.sum Q)
  let i := Fintype.card {l // isL l}
  let j := Fintype.card {l // ¬isL l}
  let σ : Fin i ⊕ Fin j ≃ Fin m :=
    ((Fintype.equivFin _).symm.sumCongr (Fintype.equivFin _).symm).trans (Equiv.sumCompl isL)
  have hij : i + j = m := by simpa using Fintype.card_congr σ
  obtain ⟨X₁, X₂, ψ, h₁, h₂, H⟩ := exists_splits S h (Homeomorph.refl (P.sum Q))
  have hfl : ∀ a, σ (Sum.inl a) = ((Fintype.equivFin {l // isL l}).symm a).1 := fun a => rfl
  have hfr : ∀ b, σ (Sum.inr b) = ((Fintype.equivFin {l // ¬isL l}).symm b).1 := fun b => rfl
  obtain ⟨B, W₁, hB, hW₁, hs₁⟩ := exists_part_submodule U H cP hC (fun a => σ (Sum.inl a))
    (σ.injective.comp Sum.inl_injective)
    (fun a => (hfl a ▸ ((Fintype.equivFin {l // isL l}).symm a).2 : isL (σ (Sum.inl a))))
    (fun l hl => (hside l).resolve_left fun h => hl ⟨_, (hfl _).trans
      (congrArg Subtype.val ((Fintype.equivFin {l // isL l}).symm_apply_apply ⟨l, h⟩))⟩)
    hh htwig
  obtain ⟨D, W₂, hD, hW₂, hs₂⟩ := exists_part_submodule U H.swap cQ hC (fun b => σ (Sum.inr b))
    (σ.injective.comp Sum.inr_injective)
    (fun b => (hside _).resolve_left
      (hfr b ▸ ((Fintype.equivFin {l // ¬isL l}).symm b).2 : ¬isL (σ (Sum.inr b))))
    (fun l hl => by_contra fun h => hl ⟨_, (hfr _).trans
      (congrArg Subtype.val ((Fintype.equivFin {l // ¬isL l}).symm_apply_apply ⟨l, h⟩))⟩)
    hh htwig
  -- the terms of `y` glue in both parts to the boundary values
  have hterm : ∀ a b, y (S.map ψ (S.sumEquiv X₁ X₂ (a, b))) ≠ 0 →
      (∃ q, S.glueAlong h₁ a = some q ∧ S.bd q = cP) ∧
        ∃ r, S.glueAlong h₂ b = some r ∧ S.bd r = cQ := fun a b hab =>
    exists_glue_of_splits H hy (hxy ▸ hxc) hab
  obtain ⟨t, ht⟩ := exists_lift_of_slices (W₁ := W₁) (W₂ := W₂) (y := S.mapLinear K ψ.symm y)
    (fun b => hs₁ b fun a hab => ⟨Option.isSome_iff_exists.2
      ⟨_, (hterm a b hab).2.choose_spec.1⟩, (hterm a b hab).1⟩)
    (fun a => by
      have e : coslice a (S.mapLinear K ψ.symm y) = S.slice K a
          (S.mapLinear K ((Manifold.swap X₂ X₁).trans ψ).symm y) := Finsupp.ext fun b => by
        rw [coslice_apply, slice_apply, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply,
          Finsupp.mapDomain_equiv_apply, Finsupp.mapDomain_equiv_apply, map_symm_symm,
          map_symm_symm, S.map_trans]
        exact congrArg (fun v => y (S.map ψ v)) (S.map_sumComm X₂ X₁ b a).symm
      rw [e]
      refine hs₂ a fun b hab => ?_
      have hab' : y (S.map ψ (S.sumEquiv X₁ X₂ (a, b))) ≠ 0 := by
        rw [S.map_trans] at hab
        exact (congrArg (fun v => y (S.map ψ v)) (S.map_sumComm X₂ X₁ b a)) ▸ hab
      exact ⟨Option.isSome_iff_exists.2 ⟨_, (hterm a b hab').1.choose_spec.1⟩,
        (hterm a b hab').2⟩)
  -- products of labels of the parts give chains in the image
  let π := finSumFinEquiv.symm.trans σ
  let τ : Equiv.Perm (Fin m) := (finCongr hij.symm).trans π
  have hCτ : C ∘ τ = appendTuple (pushBlob (⟨Sum.inl, continuous_inl⟩ : C(P, P.sum Q)))
      (pushBlob (⟨Sum.inr, continuous_inr⟩ : C(Q, P.sum Q))) hij B D := by
    funext l
    show C (σ (finSumFinEquiv.symm (Fin.cast hij.symm l))) =
      Fin.append _ _ (Fin.cast hij.symm l)
    generalize Fin.cast hij.symm l = l'
    obtain ⟨v, rfl⟩ := finSumFinEquiv.surjective l'
    rw [Equiv.symm_apply_apply]
    rcases v with a | b
    · rw [hB a, finSumFinEquiv_apply_left, Fin.append_left]; rfl
    · rw [hD b, finSumFinEquiv_apply_right, Fin.append_right]; rfl
  have hpure : ∀ u ∈ W₁, ∀ v ∈ W₂,
      pairFields P Q (S.glueLinear K h₁ u) (S.glueLinear K h₂ v) ∈ T := fun u hu v hv => by
    obtain ⟨hmem, hgen⟩ := exists_gen_pairFields U hij τ hCτ (hW₁ u hu) (hW₂ v hv)
    refine ⟨⟨_, hmem⟩, ?_, rfl⟩
    show γ ⟨_, hmem⟩ ∈ LinearMap.range ((U.blobUnion cP cQ).f m).hom
    rw [← hγ]
    exact hgen
  have hback : S.mapLinear K ψ (S.mapLinear K ψ.symm y) = y := Finsupp.ext fun v => by
    rw [Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_equiv_apply,
      Finsupp.mapDomain_equiv_apply, map_symm_symm, Equiv.apply_symm_apply]
  have hx' : x = TensorProduct.lift ((pairFields X₁ X₂).compl₁₂ W₁.subtype W₂.subtype |>.compr₂
      (S.glueLinear K h ∘ₗ S.mapLinear K ψ)) t := by
    rw [hxy]
    conv_lhs => rw [← hback, ← ht]
    suffices h' : (S.glueLinear K h ∘ₗ S.mapLinear K ψ) ∘ₗ
        TensorProduct.lift ((pairFields X₁ X₂).compl₁₂ W₁.subtype W₂.subtype) = _ from
      LinearMap.congr_fun h' t
    exact TensorProduct.ext' fun u v => rfl
  rw [SetLike.mem_coe, hx']
  clear ht hx'
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | tmul u v => exact (glueLinear_pairFields_of_splits H u.1 v.1).symm ▸ hpure u.1 u.2 v.1 v.2
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

/-- **Property disjoint-union**: over a field the disjoint union of diagrams is bijective in every
degree. -/
theorem blobUnion_bijective {P Q : Manifold (n + 1)} (cP : S.Field P.boundary)
    (cQ : S.Field Q.boundary) (m : ℕ) : Function.Bijective ((U.blobUnion cP cQ).f m).hom := by
  refine ⟨blobUnion_injective U cP cQ m, LinearMap.range_eq_top.1 (top_unique fun z _ => ?_)⟩
  let V : ∀ m, (Fin m → GluedBlob (P.sum Q)) → Submodule K (S.LinearFields K (P.sum Q)) :=
    fun _ B => U.gluedBlobLabels (P.sum Q) (sumBoundary cP cQ) B
  obtain ⟨d, rfl⟩ := Submodule.Quotient.mk_surjective
    (orderRelations V (fun B σ => U.gluedBlobLabels_comp_perm _ _ B σ) m) z
  induction d using DirectSum.induction_on with
  | zero => exact zero_mem _
  | of C x =>
    have := gen_mem_range_blobUnion U cP cQ x.2
    rwa [gen_eq (fun _ B => U.gluedBlobLabels (P.sum Q) (sumBoundary cP cQ) B) _ C x] at this
  | add a b ha hb => exact add_mem (ha trivial) (hb trivial)

end QuantisationTheory.BlobPair

end
