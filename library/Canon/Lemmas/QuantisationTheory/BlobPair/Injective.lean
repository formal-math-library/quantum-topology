/-
The gluing map of a pair of blob complexes is injective.
-/
import Canon.BlobComplex.DisjointUnion
import Canon.Lemmas.QuantisationTheory.BlobPair.SignedPair
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# The gluing map of a pair is injective, but need not be surjective

A ball followed to a glued manifold is determined on its interior, hence everywhere, so no two
blobs of the parts become one blob.  With coefficients in a Dedekind domain, for example a field
or the integers, two diagrams can therefore be read back from their pairing.  The pairing misses
every field that is not glued from fields with the given boundary values and every diagram with a
blob that comes from neither part.

## Main results

* `QuantisationTheory.BlobPair.blobPair_injective`: the pairing is injective in every degree.
* `QuantisationTheory.BlobPair.blobUnion_injective`: so is the disjoint union of diagrams.
* `QuantisationTheory.BlobPair.notMem_range_blobPair_zero`: fields outside the image.
* `QuantisationTheory.BlobPair.notMem_range_blobPair`,
  `QuantisationTheory.BlobPair.notMem_range_blobPair_of_support`: diagrams outside the image.
-/

open Set CategoryTheory MonoidalCategory BlobComplex BlobComplex.SystemOfFields
  BlobComplex.SystemOfFields.LocalRelations BlobComplex.SignedComplex TensorProduct

universe w

noncomputable section

namespace QuantisationTheory.BlobPair

variable {n : ℕ}

/-- The images of balls with interior off the boundary, as blobs. -/
def ballBlobs (M : Manifold (n + 1)) : Set (GluedBlob M) :=
  {A | ∃ (B : Manifold (n + 1)) (c : C(B, M)), B.IsBall ∧ A = parametrisations c ∧
    ∀ p, p ∉ B.boundarySet → c p ∉ M.boundarySet}

/-- A map of a ball with interior off the boundary is determined by its composite with a
gluing. -/
theorem eq_of_proj_eq {M X B : Manifold (n + 1)} (g : Gluing M X) (hB : B.IsBall)
    {c b : C(B, M)} (hc : ∀ p, p ∉ B.boundarySet → c p ∉ M.boundarySet)
    (h : ∀ p, g.proj (c p) = g.proj (b p)) (p : B) : c p = b p := by
  refine closure_minimal (fun q hq => ?_) (isClosed_eq c.continuous b.continuous)
    (hB.dense_compl_boundarySet p)
  rcases (g.proj_eq_iff _ _).1 (h q) with e | ⟨s, ⟨e, -⟩ | ⟨e, -⟩⟩
  exacts [e, (hc q hq (e ▸ (g.fst s).2)).elim, (hc q hq (e ▸ (g.snd s).2)).elim]

variable {P Q X : Manifold (n + 1)} (g : Gluing (P.sum Q) X)

/-- A blob of the first part, followed to the glued manifold. -/
abbrev fromLeft (A : GluedBlob P) : GluedBlob X :=
  pushBlob g.proj (pushBlob ⟨Sum.inl, continuous_inl⟩ A)

/-- A blob of the second part, followed to the glued manifold. -/
abbrev fromRight (A : GluedBlob Q) : GluedBlob X :=
  pushBlob g.proj (pushBlob ⟨Sum.inr, continuous_inr⟩ A)

/-- A blob of a part is determined by its image in the glued manifold. -/
theorem injOn_pushBlob {M : Manifold (n + 1)} (ι : C(M, P.sum Q)) (hι : Function.Injective ι)
    (hb : ∀ x, ι x ∈ (P.sum Q).boundarySet ↔ x ∈ M.boundarySet) :
    InjOn (fun A => pushBlob g.proj (pushBlob ι A)) (ballBlobs M) := by
  have key : ∀ {A A' : GluedBlob M}, A ∈ ballBlobs M →
      pushBlob g.proj (pushBlob ι A) ⊆ pushBlob g.proj (pushBlob ι A') → A ⊆ A' := by
    rintro A A' ⟨B, c, hB, rfl, hc⟩ hsub a ⟨φ, hφ⟩
    obtain ⟨_, ⟨b, hb', rfl⟩, hba⟩ := hsub ⟨_, ⟨a, ⟨φ, hφ⟩, rfl⟩, rfl⟩
    suffices a = b from this ▸ hb'
    refine ContinuousMap.ext fun x => ?_
    have he := eq_of_proj_eq g hB (c := ι.comp c)
      (b := ι.comp (b.comp ⟨φ.symm, φ.symm.continuous⟩)) (fun p hp h' => hc p hp ((hb _).1 h'))
      (fun p => by
        have h' := DFunLike.congr_fun hba (φ.symm p)
        simp only [ContinuousMap.comp_apply, congrFun hφ, Function.comp_apply,
          φ.apply_symm_apply] at h'
        exact h'.symm) (φ x)
    rw [congrFun hφ]
    exact (hι he).trans (congrArg b (φ.symm_apply_apply x))
  exact fun A hA A' hA' h => (key hA h.subset).antisymm (key hA' h.symm.subset)

/-- A blob of the first part and one of the second stay different after gluing. -/
theorem fromLeft_ne_fromRight {A : GluedBlob P} (hA : A ∈ ballBlobs P) (D : GluedBlob Q) :
    fromLeft g A ≠ fromRight g D := by
  obtain ⟨B, c, hB, rfl, hc⟩ := hA
  intro h
  obtain ⟨e⟩ := hB
  obtain ⟨_, ⟨b, -, rfl⟩, hba⟩ := h.subset ⟨_, ⟨c.comp ⟨e.symm, e.symm.continuous⟩,
    ⟨e.symm, rfl⟩, rfl⟩, rfl⟩
  have he := eq_of_proj_eq g ⟨e⟩
    (c := ((⟨Sum.inl, continuous_inl⟩ : C(P, P.sum Q))).comp c)
    (b := ((⟨Sum.inr, continuous_inr⟩ : C(Q, P.sum Q))).comp (b.comp ⟨e, e.continuous⟩))
    (fun p hp h' => hc p hp ((Manifold.inl_mem_boundarySet _).1 h')) (fun p => by
      have h' := DFunLike.congr_fun hba (e p)
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, e.symm_apply_apply] at h'
      exact h'.symm) (e.symm ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
  exact Sum.inl_ne_inr he

variable {S : SystemOfFields (n + 1)} {K : Type w} [CommRing K] (U : S.LocalRelations K)

/-- The blobs of a diagram with a label other than zero are distinct images of balls. -/
theorem mem_ballBlobs_of_labels_ne_bot {M : Manifold (n + 1)} {c : S.Field M.boundary} {m : ℕ}
    (B : Fin m → GluedBlob M) (hB : U.gluedBlobLabels M c B ≠ ⊥) :
    Function.Injective B ∧ range B ⊆ ballBlobs M := by
  obtain ⟨x, hx, -⟩ := not_forall₂.1 (mt Submodule.span_eq_bot.2 hB)
  obtain ⟨-, hinj, M₀, h, y, hh, -⟩ := hx
  refine ⟨hinj, range_subset_iff.2 fun i => ?_⟩
  obtain ⟨Z, A, R, d₁, d₂, e, -, hA, hat⟩ := hh i
  exact ⟨A, ⟨fun p => d₂.proj (e (Sum.inl p)),
    d₂.proj.continuous.comp (e.continuous.comp continuous_inl)⟩, hA, hat, fun p hp =>
      d₂.proj_notMem_boundary fun h' => hp ((TopManifold.mem_boundary_iff_of_isOpenEmbedding
        (e.isOpenEmbedding.comp Topology.IsOpenEmbedding.inl) p).1 h')⟩

/-- Over a Dedekind domain the tensor product of two submodules of flat modules embeds in that of
the flat modules. -/
theorem tensorMap_subtype_injective [IsDedekindDomain K] {M N : Type w} [AddCommGroup M]
    [Module K M] [AddCommGroup N] [Module K N] [Module.Flat K M] [Module.Flat K N]
    (p : Submodule K M) (q : Submodule K N) :
    Function.Injective (TensorProduct.map p.subtype q.subtype) :=
  TensorProduct.map_injective_of_flat_flat' _ _ p.subtype_injective q.subtype_injective

/-- The product of fields, then glued, is injective on combinations with given boundary values. -/
theorem glueLinear_pairFields_injective [IsDedekindDomain K] {cP : S.Field P.boundary}
    {cQ : S.Field Q.boundary} {cX : S.Field X.boundary}
    (hg : S.GluesTo g (sumBoundary cP cQ) cX) {p : Submodule K (S.LinearFields K P)}
    {q : Submodule K (S.LinearFields K Q)} (hp : p ≤ S.withBoundary K P cP)
    (hq : q ≤ S.withBoundary K Q cQ) :
    Function.Injective (TensorProduct.lift (((pairFields P Q).compr₂
      (S.glueLinear K (.glue g (.homeo (Homeomorph.refl X))))).compl₁₂ p.subtype q.subtype)) := by
  intro t t' ht
  let π := TensorProduct.lift ((pairFields (S := S) (K := K) P Q).compl₁₂ p.subtype q.subtype)
  have hπ : Function.Injective π := by
    have e : π = ((Finsupp.domLCongr (S.sumEquiv P Q)).toLinearMap ∘ₗ
        (finsuppTensorFinsupp' K (S.Field P) (S.Field Q)).toLinearMap) ∘ₗ
          TensorProduct.map p.subtype q.subtype :=
      TensorProduct.ext' fun a b => rfl
    rw [e]
    exact ((Finsupp.domLCongr (R := K) (M := K) (S.sumEquiv P Q)).injective.comp
      (finsuppTensorFinsupp' K (S.Field P) (S.Field Q)).injective).comp
        (tensorMap_subtype_injective (M := S.LinearFields K P) (N := S.LinearFields K Q) p q)
  have hmem : ∀ s, π s ∈ S.withBoundary K (P.sum Q) (sumBoundary cP cQ) := fun s => by
    induction s using TensorProduct.induction_on with
    | zero => exact (map_zero π).symm ▸ zero_mem _
    | tmul a b => exact pairFields_mem_withBoundary (hp a.2) (hq b.2)
    | add a b ha hb => exact (map_add π a b).symm ▸ add_mem ha hb
  have hcomp : ∀ s, S.glueLinear K (.glue g (.homeo (Homeomorph.refl X))) (π s) =
      TensorProduct.lift (((pairFields P Q).compr₂ (S.glueLinear K
        (.glue g (.homeo (Homeomorph.refl X))))).compl₁₂ p.subtype q.subtype) s := fun s => by
    suffices h : S.glueLinear K (.glue g (.homeo (Homeomorph.refl X))) ∘ₗ π = _ from
      LinearMap.congr_fun h s
    exact TensorProduct.ext' fun a b => rfl
  refine hπ (Finsupp.ext fun a => ?_)
  by_cases ha : π t a = 0 ∧ π t' a = 0
  · rw [ha.1, ha.2]
  have hbd : S.bd a = sumBoundary cP cQ := by
    rcases not_and_or.1 ha with h | h
    exacts [hmem t (Finsupp.mem_support_iff.2 h), hmem t' (Finsupp.mem_support_iff.2 h)]
  obtain ⟨w, hw, -⟩ := hg.exists_glueAlong a hbd
  rw [← S.glueLinear_apply_of_eq_some _ (π t) hw, ← S.glueLinear_apply_of_eq_some _ (π t') hw,
    hcomp, hcomp, ht]

variable {g}
variable {cP : S.Field P.boundary} {cQ : S.Field Q.boundary} {cX : S.Field X.boundary}

/-- The **gluing map of a pair is injective** in every degree. -/
theorem blobPair_injective [IsDedekindDomain K] (hg : S.GluesTo g (sumBoundary cP cQ) cX) (m : ℕ) :
    Function.Injective ((U.blobPair g cP cQ cX hg).f m).hom :=
  injective_of_gen (fun B σ => U.gluedBlobLabels_comp_perm P cP B σ)
    (fun B σ => U.gluedBlobLabels_comp_perm Q cQ B σ)
    (fun B σ => U.gluedBlobLabels_comp_perm X cX B σ)
    (fun B i => U.gluedBlobLabels_le P cP B i) (fun B i => U.gluedBlobLabels_le Q cQ B i)
    (fromLeft g) (fromRight g)
    ((pairFields P Q).compr₂ (S.glueLinear K (.glue g (.homeo (Homeomorph.refl X)))))
    _ (fun h _ _ _ _ hx hz => mem_appendTuple _ _ _ (U.glueLinear_pairFields_mem hg) h hx hz)
    (fun h _ _ _ _ hx hz => U.blobPair_gen g hg h hx hz)
    (injOn_pushBlob g _ Sum.inl_injective fun x => Manifold.inl_mem_boundarySet x)
    (injOn_pushBlob g _ Sum.inr_injective fun x => Manifold.inr_mem_boundarySet x)
    (fun _ hA D _ => fromLeft_ne_fromRight g hA D)
    (fun B hB => mem_ballBlobs_of_labels_ne_bot U B hB)
    (fun D hD => mem_ballBlobs_of_labels_ne_bot U D hD)
    (fun _ _ => glueLinear_pairFields_injective g hg (fun _ => U.mem_withBoundary_of_mem)
      fun _ => U.mem_withBoundary_of_mem)

/-- The **disjoint union of diagrams is injective** in every degree. -/
theorem blobUnion_injective [IsDedekindDomain K] (cP : S.Field P.boundary) (cQ : S.Field Q.boundary)
    (m : ℕ) : Function.Injective ((U.blobUnion cP cQ).f m).hom :=
  injective_of_gen (fun B σ => U.gluedBlobLabels_comp_perm P cP B σ)
    (fun B σ => U.gluedBlobLabels_comp_perm Q cQ B σ)
    (fun B σ => U.gluedBlobLabels_comp_perm (P.sum Q) (sumBoundary cP cQ) B σ)
    (fun B i => U.gluedBlobLabels_le P cP B i) (fun B i => U.gluedBlobLabels_le Q cQ B i)
    (pushBlob (⟨Sum.inl, continuous_inl⟩ : C(P, P.sum Q)))
    (pushBlob (⟨Sum.inr, continuous_inr⟩ : C(Q, P.sum Q))) (pairFields P Q)
    _ (fun h _ _ _ _ hx hz => mem_appendTuple _ _ _ U.pairFields_mem_append h hx hz)
    (fun h _ _ _ _ hx hz => U.blobUnion_gen h hx hz)
    (pushBlob_injective Sum.inl_injective).injOn (pushBlob_injective Sum.inr_injective).injOn
    (fun A hA D _ e => by
      obtain ⟨B, c, hB, rfl, -⟩ := hA
      have h := congrArg blobSupport e
      rw [blobSupport_pushBlob, blobSupport_pushBlob,
        blobSupport_parametrisations hB c.continuous] at h
      obtain ⟨ψ⟩ := hB
      obtain ⟨q, -, hq⟩ := h.subset
        (mem_image_of_mem _ (mem_range_self (ψ.symm ⟨0, Metric.mem_closedBall_self zero_le_one⟩)))
      exact Sum.inr_ne_inl hq)
    (fun B hB => mem_ballBlobs_of_labels_ne_bot U B hB)
    (fun D hD => mem_ballBlobs_of_labels_ne_bot U D hD)
    fun B D => by
      have e : TensorProduct.lift ((pairFields (S := S) (K := K) P Q).compl₁₂
          (U.gluedBlobLabels P cP B).subtype (U.gluedBlobLabels Q cQ D).subtype) =
          ((Finsupp.domLCongr (R := K) (M := K) (S.sumEquiv P Q)).toLinearMap ∘ₗ
            (finsuppTensorFinsupp' K (S.Field P) (S.Field Q)).toLinearMap) ∘ₗ
              TensorProduct.map (U.gluedBlobLabels P cP B).subtype
                (U.gluedBlobLabels Q cQ D).subtype :=
        TensorProduct.ext' fun a b => rfl
      rw [e]
      exact ((Finsupp.domLCongr (R := K) (M := K) (S.sumEquiv P Q)).injective.comp
        (finsuppTensorFinsupp' K (S.Field P) (S.Field Q)).injective).comp
          (tensorMap_subtype_injective (M := S.LinearFields K P) (N := S.LinearFields K Q) _ _)

/-- A field that is not glued from fields with the given boundary values is outside the image. -/
theorem notMem_range_blobPair_zero [Nontrivial K] (hg : S.GluesTo g (sumBoundary cP cQ) cX)
    (w : S.Field X) (hw : S.bd w = cX)
    (h : ∀ a b, S.bd a = cP → S.bd b = cQ →
      S.glueAlong (.glue g (.homeo (Homeomorph.refl X))) (S.sumEquiv P Q (a, b)) ≠ some w) :
    gen (fun _ B => U.gluedBlobLabels X cX B) (fun B σ => U.gluedBlobLabels_comp_perm X cX B σ)
        Fin.elim0 (Finsupp.single w (1 : K)) ∉
      LinearMap.range ((U.blobPair g cP cQ cX hg).f 0).hom := by
  rintro ⟨z, hz⟩
  let θ := chainsZeroLift (fun _ B => U.gluedBlobLabels X cX B)
    (fun B σ => U.gluedBlobLabels_comp_perm X cX B σ)
    fun B => Finsupp.lapply w ∘ₗ (U.gluedBlobLabels X cX B).subtype
  have hθ : θ ∘ₗ ((U.blobPair g cP cQ cX hg).f 0).hom = 0 := by
    refine tensor_ext (fun B σ => U.gluedBlobLabels_comp_perm P cP B σ)
      (fun B σ => U.gluedBlobLabels_comp_perm Q cQ B σ) (fun B i => U.gluedBlobLabels_le P cP B i)
      (fun B i => U.gluedBlobLabels_le Q cQ B i) fun h' B x D y hx hy => ?_
    refine (congrArg θ (U.blobPair_gen g hg h' hx hy)).trans ?_
    refine (chainsZeroLift_gen _ _ _ (mem_appendTuple _ _
      ((pairFields P Q).compr₂ (S.glueLinear K (.glue g (.homeo (Homeomorph.refl X)))))
      (U.glueLinear_pairFields_mem hg) h' hx hy)).trans ?_
    by_contra hne
    obtain ⟨p, hp, hpw⟩ := S.exists_of_mem_support_glueLinear K
      (Finsupp.mem_support_iff.2 hne)
    obtain ⟨a, ha, b, hb, rfl⟩ := exists_of_mem_support_pairFields hp
    exact h a b (U.mem_withBoundary_of_mem hx ha) (U.mem_withBoundary_of_mem hy hb) hpw
  have hmem : Finsupp.single w (1 : K) ∈ U.gluedBlobLabels X cX Fin.elim0 :=
    Submodule.subset_span ⟨Finsupp.single_mem_supported K 1 hw,
      Function.injective_of_subsingleton _, X, .homeo (Homeomorph.refl X), Finsupp.single w 1,
      fun i => i.elim0, fun _ _ => rfl, by simp [glueLinear, glueAlong_refl], fun i => i.elim0⟩
  have h0 := ((chainsZeroLift_gen _ _ (fun B => Finsupp.lapply w ∘ₗ
    (U.gluedBlobLabels X cX B).subtype) hmem).symm.trans
      ((congrArg θ hz).symm.trans (LinearMap.congr_fun hθ z)))
  simp at h0

local instance {M : Manifold (n + 1)} (V : ∀ m, (Fin m → GluedBlob M) →
    Submodule K (S.LinearFields K M)) (m : ℕ) : AddCommGroup (Diagrams V m) :=
  @DirectSum.instAddCommGroup (Fin m → GluedBlob M) (fun B => ↥(V m B)) fun B =>
    (V m B).addCommGroup

/-- A diagram with a blob that comes from neither part is outside the image. -/
theorem notMem_range_blobPair (hg : S.GluesTo g (sumBoundary cP cQ) cX) {m : ℕ}
    {C : Fin m → GluedBlob X} {x : S.LinearFields K X} (hx : x ∈ U.gluedBlobLabels X cX C)
    (hx0 : x ≠ 0) {l : Fin m} (hl : ∀ A, C l ≠ fromLeft g A) (hr : ∀ A, C l ≠ fromRight g A) :
    gen (fun _ B => U.gluedBlobLabels X cX B) (fun B σ => U.gluedBlobLabels_comp_perm X cX B σ)
        C x ∉ LinearMap.range ((U.blobPair g cP cQ cX hg).f m).hom := by
  classical
  rintro ⟨z, hz⟩
  let V : ∀ m, (Fin m → GluedBlob X) → Submodule K (S.LinearFields K X) :=
    fun _ B => U.gluedBlobLabels X cX B
  have hperm : ∀ {m} (B : Fin m → GluedBlob X) (σ : Equiv.Perm (Fin m)),
      V m (B ∘ σ) = V m B := fun B σ => U.gluedBlobLabels_comp_perm X cX B σ
  have hC := (mem_ballBlobs_of_labels_ne_bot U C fun e =>
    hx0 ((Submodule.eq_bot_iff _).1 e x hx)).1
  let θ : Chains V hperm m →ₗ[K] ↥(V m (rep C)) :=
    DirectSum.component K (Fin m → GluedBlob X) (fun B => ↥(V m B)) (rep C) ∘ₗ straighten V hperm m
  have hθ : θ ∘ₗ ((U.blobPair g cP cQ cX hg).f m).hom = 0 := by
    refine tensor_ext (k := K) (A := ↥(V m (rep C)))
      (fun B σ => U.gluedBlobLabels_comp_perm P cP B σ)
      (fun B σ => U.gluedBlobLabels_comp_perm Q cQ B σ) (fun B i => U.gluedBlobLabels_le P cP B i)
      (fun B i => U.gluedBlobLabels_le Q cQ B i) fun {i j} h B u D v hu hv => ?_
    refine (congrArg θ (U.blobPair_gen g hg h hu hv)).trans ?_
    have hmem := mem_appendTuple _ _
      ((pairFields P Q).compr₂ (S.glueLinear K (.glue g (.homeo (Homeomorph.refl X)))))
      (U.glueLinear_pairFields_mem hg) h hu hv
    by_cases h0 : S.glueLinear K (.glue g (.homeo (Homeomorph.refl X))) (pairFields P Q u v) = 0
    · rw [h0, gen_zero (V := V) hperm, map_zero]
      rfl
    refine component_straighten_of_ne V hperm
      (mem_ballBlobs_of_labels_ne_bot U _ fun e => h0 ((Submodule.eq_bot_iff _).1 e _ hmem)).1
      hmem fun e => ?_
    obtain ⟨k, hk⟩ := (show range C = range (appendTuple (fromLeft g) (fromRight g) h B D) by
      rw [← range_rep C, ← e, range_rep]).subset (mem_range_self l)
    by_cases hk' : (k : ℕ) < i
    · rw [appendTuple_of_lt _ _ h _ _ k hk'] at hk
      exact hl _ hk.symm
    · rw [appendTuple_of_le _ _ h _ _ k (not_lt.1 hk')] at hk
      exact hr _ hk.symm
  have h0 : θ (gen V hperm C x) = 0 := (congrArg θ hz).symm.trans (LinearMap.congr_fun hθ z)
  rw [LinearMap.comp_apply, straighten_gen V hperm hC hx, map_zsmul] at h0
  have h1 := congrArg Subtype.val h0
  rw [Submodule.coe_smul_of_tower, component_single V rfl] at h1
  rcases Int.units_eq_one_or (Equiv.Perm.sign (order C)) with e | e <;>
    simp [e, hx0] at h1

/-- A diagram with a blob that reaches into both parts is outside the image. -/
theorem notMem_range_blobPair_of_support (hg : S.GluesTo g (sumBoundary cP cQ) cX) {m : ℕ}
    {C : Fin m → GluedBlob X} {x : S.LinearFields K X} (hx : x ∈ U.gluedBlobLabels X cX C)
    (hx0 : x ≠ 0) {l : Fin m}
    (hl : ¬blobSupport (C l) ⊆ range fun p : P => g.proj (Sum.inl p))
    (hr : ¬blobSupport (C l) ⊆ range fun q : Q => g.proj (Sum.inr q)) :
    gen (fun _ B => U.gluedBlobLabels X cX B) (fun B σ => U.gluedBlobLabels_comp_perm X cX B σ)
        C x ∉ LinearMap.range ((U.blobPair g cP cQ cX hg).f m).hom :=
  notMem_range_blobPair U hg hx hx0
    (fun A e => hl (by
      rw [e, fromLeft, blobSupport_pushBlob, blobSupport_pushBlob, image_image]
      exact image_subset_range _ _))
    fun A e => hr (by
      rw [e, fromRight, blobSupport_pushBlob, blobSupport_pushBlob, image_image]
      exact image_subset_range _ _)

end QuantisationTheory.BlobPair

end
