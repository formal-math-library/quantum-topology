/-
Decompositions of a disjoint union, stage by stage.
-/
import Canon.BlobComplex.DisjointUnion
import Canon.Lemmas.ChainFactorization.Blob.Components

/-!
# Decompositions of a disjoint union, stage by stage

A decomposition of a manifold that is a disjoint union of two parts is a decomposition of each
part, and so is each of its stages.  A relation on a ball component of a stage that lies in the
first part is a relation on every combination obtained by fixing a field on the second part.

## Main results

* `QuantisationTheory.BlobPair.exists_splits`: the two decompositions, with all their stages.
* `QuantisationTheory.BlobPair.Splits.exists_blob`: a blob in the first part, with its relations.
-/

open Set Topology BlobComplex BlobComplex.SystemOfFields BlobComplex.SystemOfFields.LocalRelations

universe w

noncomputable section

namespace QuantisationTheory.BlobPair

variable {N k : ℕ}

/-- The decompositions `h₁` and `h₂` of the parts `A` and `B` of `T` are the parts of the
decomposition `h` of `T`, at every stage. -/
structure Splits (S : SystemOfFields N) {A B T X X₁ X₂ : Manifold k} (φ : A.sum B ≃ₜ T)
    (ψ : X₁.sum X₂ ≃ₜ X) (h : GluingSequence X T) (h₁ : GluingSequence X₁ A)
    (h₂ : GluingSequence X₂ B) : Prop where
  proj_inl : ∀ a, h.proj (ψ (Sum.inl a)) = φ (Sum.inl (h₁.proj a))
  proj_inr : ∀ b, h.proj (ψ (Sum.inr b)) = φ (Sum.inr (h₂.proj b))
  glue : ∀ a b, S.glueAlong h (S.map ψ (S.sumEquiv X₁ X₂ (a, b))) =
    (S.glueAlong h₁ a).bind fun q => (S.glueAlong h₂ b).map fun r =>
      S.map φ (S.sumEquiv A B (q, r))
  stage : ∀ {Z : Manifold k} {d₁ : GluingSequence X Z} {d₂ : GluingSequence Z T},
    h.IsStage d₁ d₂ → ∃ (Z₁ Z₂ : Manifold k) (χ : Z₁.sum Z₂ ≃ₜ Z) (a₁ : GluingSequence X₁ Z₁)
      (b₁ : GluingSequence Z₁ A) (a₂ : GluingSequence X₂ Z₂) (b₂ : GluingSequence Z₂ B),
      h₁.IsStage a₁ b₁ ∧ h₂.IsStage a₂ b₂ ∧
      (∀ z, d₂.proj (χ (Sum.inl z)) = φ (Sum.inl (b₁.proj z))) ∧
      (∀ z, d₂.proj (χ (Sum.inr z)) = φ (Sum.inr (b₂.proj z))) ∧
      ∀ a b, S.glueAlong d₁ (S.map ψ (S.sumEquiv X₁ X₂ (a, b))) =
        (S.glueAlong a₁ a).bind fun q => (S.glueAlong a₂ b).map fun r =>
          S.map χ (S.sumEquiv Z₁ Z₂ (q, r))

/-- Every decomposition of a disjoint union splits, stage by stage. -/
theorem exists_splits (S : SystemOfFields N) : ∀ {k : ℕ} {X T : Manifold k}
    (h : GluingSequence X T) {A B : Manifold k} (φ : A.sum B ≃ₜ T),
    ∃ (X₁ X₂ : Manifold k) (ψ : X₁.sum X₂ ≃ₜ X) (h₁ : GluingSequence X₁ A)
      (h₂ : GluingSequence X₂ B), Splits S φ ψ h h₁ h₂
  | _, _, _, .homeo e, A, B, φ => by
    refine ⟨A, B, φ.trans e.symm, .homeo (Homeomorph.refl A), .homeo (Homeomorph.refl B),
      fun a => e.apply_symm_apply _, fun b => e.apply_symm_apply _, fun a b => ?_, ?_⟩
    · show some (S.map e (S.map (φ.trans e.symm) (S.sumEquiv A B (a, b)))) =
        some (S.map φ (S.sumEquiv A B (S.map (Homeomorph.refl A) a, S.map (Homeomorph.refl B) b)))
      rw [← S.map_trans, S.map_refl, S.map_refl,
        show (φ.trans e.symm).trans e = φ from Homeomorph.ext fun x => e.apply_symm_apply _]
    · intro Z d₁ d₂ H
      cases H
      exact ⟨A, B, φ.trans e.symm, .homeo (Homeomorph.refl A), .homeo (Homeomorph.refl A),
        .homeo (Homeomorph.refl B), .homeo (Homeomorph.refl B), .here _, .here _,
        fun z => e.apply_symm_apply _, fun z => e.apply_symm_apply _, fun a b => by
          simp [glueAlong_refl]⟩
  | _, X, _, .glue g h, A, B, φ => by
    obtain ⟨Y₁, Y₂, χ, h₁, h₂, H⟩ := exists_splits S h φ
    let jl : C(Y₁, _) := ⟨fun z => χ (Sum.inl z), χ.continuous.comp continuous_inl⟩
    let jr : C(Y₂, _) := ⟨fun z => χ (Sum.inr z), χ.continuous.comp continuous_inr⟩
    have hr₁ : IsClopen (range jl) := ⟨(isCompact_range jl.continuous).isClosed,
      (χ.isOpenEmbedding.comp IsOpenEmbedding.inl).isOpen_range⟩
    have hU : IsClopen (g.proj ⁻¹' range jl) := hr₁.preimage g.proj.continuous
    have hcompl : (range jl)ᶜ = range jr := by
      refine Subset.antisymm (fun z hz => ?_) ?_
      · obtain ⟨u | u, rfl⟩ := χ.surjective z
        exacts [absurd ⟨u, rfl⟩ hz, ⟨u, rfl⟩]
      · rintro _ ⟨v, rfl⟩ ⟨u, hu⟩
        exact Sum.inl_ne_inr (χ.injective hu)
    obtain ⟨g₁, hg₁⟩ := g.exists_restrict
      (⟨Subtype.val, continuous_subtype_val⟩ : C(X.clopen _ hU, X))
      hU.isOpen.isOpenEmbedding_subtypeVal jl (χ.injective.comp Sum.inl_injective)
      Subtype.range_coe
    obtain ⟨g₂, hg₂⟩ := g.exists_restrict
      (⟨Subtype.val, continuous_subtype_val⟩ : C(X.clopen _ hU.compl, X))
      hU.compl.isOpen.isOpenEmbedding_subtypeVal jr (χ.injective.comp Sum.inr_injective)
      (Subtype.range_coe.trans (by rw [← hcompl, preimage_compl]))
    let ψ := X.clopenSum _ hU
    let g' : Gluing ((X.clopen _ hU).sum (X.clopen _ hU.compl)) (Y₁.sum Y₂) :=
      { g.precomp ψ with
        proj := (⟨χ.symm, χ.symm.continuous⟩ : C(_, Y₁.sum Y₂)).comp (g.precomp ψ).proj
        proj_surjective := χ.symm.surjective.comp (g.precomp ψ).proj_surjective
        proj_eq_iff := fun x y => χ.symm.injective.eq_iff.trans ((g.precomp ψ).proj_eq_iff x y) }
    have hglue : ∀ a b, S.glue g (S.map ψ (S.sumEquiv _ _ (a, b))) =
        (S.glue g₁ a).bind fun u => (S.glue g₂ b).map fun v =>
          S.map χ (S.sumEquiv Y₁ Y₂ (u, v)) := fun a b => by
      rw [S.glue_map g' g ψ χ (fun p => (χ.apply_symm_apply _).symm),
        S.glue_sumEquiv g₁ g₂ g' (fun p => χ.injective ((χ.apply_symm_apply _).trans (hg₁ p).symm))
          (fun p => χ.injective ((χ.apply_symm_apply _).trans (hg₂ p).symm))]
      cases S.glue g₁ a <;> cases S.glue g₂ b <;> rfl
    refine ⟨_, _, ψ, .glue g₁ h₁, .glue g₂ h₂, fun a => ?_, fun b => ?_, fun a b => ?_, ?_⟩
    · exact (congrArg h.proj (hg₁ a).symm).trans (H.proj_inl _)
    · exact (congrArg h.proj (hg₂ b).symm).trans (H.proj_inr _)
    · show (S.glue g (S.map ψ _)).bind (S.glueAlong h) =
        ((S.glue g₁ a).bind (S.glueAlong h₁)).bind fun q =>
          ((S.glue g₂ b).bind (S.glueAlong h₂)).map _
      rw [hglue]
      cases S.glue g₁ a with
      | none => rfl
      | some u =>
        cases S.glue g₂ b with
        | none => cases h' : S.glueAlong h₁ u <;> simp [h']
        | some v => exact H.glue u v
    · intro Z d₁ d₂ hs
      cases hs with
      | here =>
        exact ⟨_, _, ψ, .homeo (Homeomorph.refl _), .glue g₁ h₁, .homeo (Homeomorph.refl _),
          .glue g₂ h₂, .here _, .here _,
          fun z => (congrArg h.proj (hg₁ z).symm).trans (H.proj_inl _),
          fun z => (congrArg h.proj (hg₂ z).symm).trans (H.proj_inr _), fun a b => by
            simp [glueAlong_refl]⟩
      | later _ hs' =>
        obtain ⟨Z₁, Z₂, χ', a₁, b₁, a₂, b₂, s₁, s₂, p₁, p₂, hval⟩ := H.stage hs'
        refine ⟨Z₁, Z₂, χ', .glue g₁ a₁, b₁, .glue g₂ a₂, b₂, .later g₁ s₁, .later g₂ s₂, p₁, p₂,
          fun a b => ?_⟩
        show (S.glue g (S.map ψ _)).bind _ = ((S.glue g₁ a).bind (S.glueAlong a₁)).bind fun q =>
          ((S.glue g₂ b).bind (S.glueAlong a₂)).map _
        rw [hglue]
        cases S.glue g₁ a with
        | none => rfl
        | some u =>
          cases S.glue g₂ b with
          | none => cases h' : S.glueAlong a₁ u <;> simp [h']
          | some v => exact hval u v

variable {S : SystemOfFields N}

/-- The parts may be taken in the other order. -/
theorem Splits.swap {A B T X X₁ X₂ : Manifold k} {φ : A.sum B ≃ₜ T} {ψ : X₁.sum X₂ ≃ₜ X}
    {h : GluingSequence X T} {h₁ : GluingSequence X₁ A} {h₂ : GluingSequence X₂ B}
    (H : Splits S φ ψ h h₁ h₂) :
    Splits S ((Manifold.swap B A).trans φ) ((Manifold.swap X₂ X₁).trans ψ) h h₂ h₁ where
  proj_inl := H.proj_inr
  proj_inr := H.proj_inl
  glue a b := by
    have hsw : ∀ (U V : Manifold k) u v, S.map (Manifold.swap U V) (S.sumEquiv U V (u, v)) =
        S.sumEquiv V U (v, u) := S.map_sumComm
    rw [S.map_trans, hsw, H.glue]
    cases S.glueAlong h₁ b <;> cases S.glueAlong h₂ a <;> simp [S.map_trans, hsw]
  stage hs := by
    obtain ⟨Z₁, Z₂, χ, a₁, b₁, a₂, b₂, s₁, s₂, p₁, p₂, hval⟩ := H.stage hs
    refine ⟨Z₂, Z₁, (Manifold.swap Z₂ Z₁).trans χ, a₂, b₂, a₁, b₁,
      s₂, s₁, p₂, p₁, fun a b => ?_⟩
    have hsw : ∀ (U V : Manifold k) u v, S.map (Manifold.swap U V) (S.sumEquiv U V (u, v)) =
        S.sumEquiv V U (v, u) := S.map_sumComm
    rw [S.map_trans, hsw, hval]
    cases S.glueAlong a₁ b <;> cases S.glueAlong a₂ a <;> simp [S.map_trans, hsw]

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [CommRing K]

/-- A relation on a component of the first of two parts is one on each slice. -/
theorem slice_mem_restrictionMem {U : ∀ D : Manifold (n + 1), D.IsBall → S.Field D.boundary →
      Submodule K (S.LinearFields K D)} {P R R₁ Z Z₁ Z₂ : Manifold (n + 1)} (hP : P.IsBall)
    {e : P.sum R ≃ₜ Z} {e₁ : P.sum R₁ ≃ₜ Z₁} {χ : Z₁.sum Z₂ ≃ₜ Z}
    (he : ∀ p, χ (Sum.inl (e₁ (Sum.inl p))) = e (Sum.inl p)) {z : S.LinearFields K Z}
    (hz : z ∈ S.restrictionMem K U hP e) (z₂ : S.Field Z₂) :
    S.slice K z₂ (S.mapLinear K χ.symm z) ∈ S.restrictionMem K U hP e₁ := by
  let a : (P.sum R₁).sum Z₂ ≃ₜ P.sum (R₁.sum Z₂) := Homeomorph.sumAssoc P R₁ Z₂
  let c : (P.sum R₁).sum Z₂ ≃ₜ Z₁.sum Z₂ := e₁.sumCongr (Homeomorph.refl Z₂)
  obtain ⟨θ, hθ⟩ := exists_homeomorph_inr (a.symm.trans (c.trans (χ.trans e.symm))) fun p => by
    show e.symm (χ (Sum.inl (e₁ (Sum.inl p)))) = _
    rw [he]
    exact e.symm_apply_apply _
  refine (Submodule.mem_iInf _).2 fun r₁ => ?_
  have := (Submodule.mem_iInf _).1 hz (S.map θ (S.sumEquiv R₁ Z₂ (r₁, z₂)))
  rw [Submodule.mem_comap, LinearMap.comp_apply] at this ⊢
  convert this using 1
  ext p
  simp only [slice, Finsupp.lcomapDomain, LinearMap.coe_mk, AddHom.coe_mk,
    Finsupp.comapDomain_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_equiv_apply]
  refine congrArg z ?_
  rw [map_symm_symm, map_symm_symm, map_symm_symm]
  let b : P.sum (R₁.sum Z₂) ≃ₜ P.sum R := (Homeomorph.refl P).sumCongr θ
  have h1 : S.sumEquiv P R (p, S.map θ (S.sumEquiv R₁ Z₂ (r₁, z₂))) =
      S.map b (S.map a (S.sumEquiv (P.sum R₁) Z₂ (S.sumEquiv P R₁ (p, r₁), z₂))) := by
    rw [S.map_sumAssoc, S.map_sumEquiv, S.map_refl]
  have h2 : S.sumEquiv Z₁ Z₂ (S.map e₁ (S.sumEquiv P R₁ (p, r₁)), z₂) =
      S.map c (S.sumEquiv (P.sum R₁) Z₂ (S.sumEquiv P R₁ (p, r₁), z₂)) := by
    rw [S.map_sumEquiv, S.map_refl]
  rw [h1, h2, ← S.map_trans, ← S.map_trans, ← S.map_trans]
  refine congrArg (fun f => S.map f _) (Homeomorph.ext fun v => ?_)
  rcases v with (v | v) | v
  · exact he v
  · exact ((congrArg e (hθ (Sum.inl v)).symm).trans (e.apply_symm_apply _)).symm
  · exact ((congrArg e (hθ (Sum.inr v)).symm).trans (e.apply_symm_apply _)).symm

/-- A stage glues each slice of a combination. -/
theorem slice_glueLinear {X X₁ X₂ Z Z₁ Z₂ : Manifold (n + 1)} {ψ : X₁.sum X₂ ≃ₜ X}
    {χ : Z₁.sum Z₂ ≃ₜ Z} {d : GluingSequence X Z} {d₁ : GluingSequence X₁ Z₁}
    {d₂ : GluingSequence X₂ Z₂}
    (hd : ∀ a b, S.glueAlong d (S.map ψ (S.sumEquiv X₁ X₂ (a, b))) =
      (S.glueAlong d₁ a).bind fun q => (S.glueAlong d₂ b).map fun r =>
        S.map χ (S.sumEquiv Z₁ Z₂ (q, r)))
    {b : S.Field X₂} {z₂ : S.Field Z₂} (hb : S.glueAlong d₂ b = some z₂)
    (y : S.LinearFields K X) :
    S.glueLinear K d₁ (S.slice K b (S.mapLinear K ψ.symm y)) =
      S.slice K z₂ (S.mapLinear K χ.symm (S.glueLinear K d y)) := by
  suffices h : S.glueLinear K d₁ ∘ₗ S.slice K b ∘ₗ S.mapLinear K ψ.symm =
      S.slice K z₂ ∘ₗ S.mapLinear K χ.symm ∘ₗ S.glueLinear K d from LinearMap.congr_fun h y
  classical
  refine Finsupp.lhom_ext fun v t => ?_
  obtain ⟨w, rfl⟩ := (S.map ψ).surjective v
  obtain ⟨⟨a, b'⟩, rfl⟩ := (S.sumEquiv X₁ X₂).surjective w
  have hback : ∀ {U V : Manifold (n + 1)} (f : U ≃ₜ V) (u : S.Field U),
      S.map f.symm (S.map f u) = u := fun f u => by
    rw [← S.map_trans, Homeomorph.self_trans_symm, S.map_refl]
  have hsl : ∀ {U V : Manifold (n + 1)} (r r' : S.Field V) (u : S.Field U),
      S.slice K r (Finsupp.single (S.sumEquiv U V (u, r')) t) =
        if r' = r then Finsupp.single u t else 0 := fun {U V} r r' u => by
    refine Finsupp.ext fun p => ?_
    simp only [slice, Finsupp.lcomapDomain, LinearMap.coe_mk, AddHom.coe_mk,
      Finsupp.comapDomain_apply, Finsupp.single_apply, (S.sumEquiv U V).injective.eq_iff,
      Prod.mk.injEq]
    by_cases hr : r' = r <;> simp [hr, Finsupp.single_apply]
  have hgl : ∀ {U V : Manifold (n + 1)} (f : GluingSequence U V) (u : S.Field U),
      S.glueLinear K f (Finsupp.single u t) =
        (S.glueAlong f u).elim 0 fun v => Finsupp.single v t := fun f u => by
    rw [glueLinear, Finsupp.linearCombination_single]
    cases S.glueAlong f u <;> simp
  simp only [LinearMap.comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, hback,
    hsl, hgl, hd]
  by_cases hbb : b' = b
  · subst hbb
    rw [if_pos rfl, hgl, hb]
    cases S.glueAlong d₁ a <;> simp [hback, hsl]
  · rw [if_neg hbb, map_zero]
    cases S.glueAlong d₁ a with
    | none => simp
    | some q =>
      cases hb' : S.glueAlong d₂ b' with
      | none => simp
      | some r =>
        have hne : r ≠ z₂ := fun e => hbb (S.eq_of_glueAlong_eq_some d₂ hb' (e ▸ hb))
        simp [hback, hsl, hne]

/-- A blob in the first part is a blob of its decomposition, and a relation on it holds for the
slices. -/
theorem Splits.exists_blob {U : ∀ D : Manifold (n + 1), D.IsBall → S.Field D.boundary →
      Submodule K (S.LinearFields K D)} {A B T X X₁ X₂ : Manifold (n + 1)} {φ : A.sum B ≃ₜ T}
    {ψ : X₁.sum X₂ ≃ₜ X} {h : GluingSequence X T} {h₁ : GluingSequence X₁ A}
    {h₂ : GluingSequence X₂ B} (H : Splits S φ ψ h h₁ h₂) {Z P R : Manifold (n + 1)}
    {d₁ : GluingSequence X Z} {d₂ : GluingSequence Z T} {e : P.sum R ≃ₜ Z} {C : GluedBlob T}
    (hC : IsGluedBlobAt h C d₁ d₂ e) (hside : blobSupport C ⊆ range fun a : A => φ (Sum.inl a)) :
    ∃ (C₁ : GluedBlob A) (Z₁ R₁ : Manifold (n + 1)) (a₁ : GluingSequence X₁ Z₁)
      (b₁ : GluingSequence Z₁ A) (e₁ : P.sum R₁ ≃ₜ Z₁),
      C = pushBlob ⟨fun a => φ (Sum.inl a), φ.continuous.comp continuous_inl⟩ C₁ ∧
      IsGluedBlobAt h₁ C₁ a₁ b₁ e₁ ∧
      ∀ (hP : P.IsBall) (y : S.LinearFields K X),
        S.glueLinear K d₁ y ∈ S.restrictionMem K U hP e → ∀ b, (S.glueAlong h₂ b).isSome →
          S.glueLinear K a₁ (S.slice K b (S.mapLinear K ψ.symm y)) ∈
            S.restrictionMem K U hP e₁ := by
  obtain ⟨Z₁, Z₂, χ, a₁, b₁, a₂, b₂, s₁, s₂, p₁, p₂, hval⟩ := H.stage hC.1
  have hι : ∀ p, ∃ z, χ (Sum.inl z) = e (Sum.inl p) := fun p => by
    obtain ⟨z | z, hz⟩ := χ.surjective (e (Sum.inl p))
    · exact ⟨z, hz⟩
    · obtain ⟨a, ha⟩ := hside (hC.blobSupport_eq.symm.subset (mem_range_self p))
      rw [← hz, p₂] at ha
      exact absurd (φ.injective ha) Sum.inl_ne_inr
  choose ι hι using hι
  have hχ : IsOpenEmbedding fun z : Z₁ => χ (Sum.inl z) :=
    χ.isOpenEmbedding.comp IsOpenEmbedding.inl
  have hcomp : (fun z : Z₁ => χ (Sum.inl z)) ∘ ι = e ∘ Sum.inl := funext hι
  have hιc : Continuous ι := hχ.isEmbedding.continuous_iff.2
    (by rw [hcomp]; exact e.continuous.comp continuous_inl)
  have hιo : IsOpenEmbedding ι := IsOpenEmbedding.of_comp ι hχ
    (by rw [hcomp]; exact e.isOpenEmbedding.comp IsOpenEmbedding.inl)
  obtain ⟨R₁, e₁, he₁⟩ := Manifold.exists_complement ⟨ι, hιc⟩ hιo
  refine ⟨parametrisations fun p => b₁.proj (e₁ (Sum.inl p)), Z₁, R₁, a₁, b₁, e₁, ?_,
    ⟨s₁, hC.2.1, rfl⟩, fun hP y hy b hb => ?_⟩
  · rw [hC.2.2, pushBlob_parametrisations _ (g := fun p => b₁.proj (e₁ (Sum.inl p)))
      (b₁.proj.continuous.comp (e₁.continuous.comp continuous_inl))]
    refine congrArg parametrisations (funext fun p => ?_)
    show d₂.proj (e (Sum.inl p)) = φ (Sum.inl (b₁.proj (e₁ (Sum.inl p))))
    rw [← hι p, p₁, he₁]
    rfl
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hb
    rw [S.glueAlong_stage s₂ b] at hv
    obtain ⟨z₂, hz₂, -⟩ := Option.bind_eq_some_iff.1 hv
    rw [slice_glueLinear hval hz₂ y]
    exact slice_mem_restrictionMem hP
      (fun p => (congrArg (fun z => χ (Sum.inl z)) (he₁ p)).trans (hι p)) hy z₂

end QuantisationTheory.BlobPair

end
