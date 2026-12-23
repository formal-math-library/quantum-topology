/-
The map of a replacement on a surface that is a disjoint union with the replaced part.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.States
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.GluedReplacement

/-!
# Replacement in a disjoint union

When the replaced part is a union of components of the surface, so that the surface is its
disjoint union with the rest, the map of the replacement is the tensor product of the map of the
relative complex with the identity of the rest.

## Main results

* `TuraevViro.Excision.IsReplacement.of_union`: the replacement of a component.
* `TuraevViro.Excision.IsReplacement.partialMap_comp_spaceUnion`: the map of the replacement.
-/

universe w v u

noncomputable section

namespace TuraevViro.Excision

open CategoryTheory MonoidalCategory Autonomous TensorCat PreAbstractSimplicialComplex
  RelativeComplex
open ShortProofs.TuraevViro (IsDisjointUnion exists_eq_of_bijective_elim map_tensorUnion)
open scoped TensorProduct

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {n₁ n₂ nS nS' nR mW mM : ℕ} {ι ι' ιR : Type}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι → Fin n₁}
  {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι → Fin n₂}
  {KS : PreAbstractSimplicialComplex (Fin nS)} {PS : Set (Fin 3 → Fin nS)} {vS : ι' → Fin nS}
  {KS' : PreAbstractSimplicialComplex (Fin nS')} {PS' : Set (Fin 3 → Fin nS')}
  {vS' : ι' → Fin nS'}
  {KR : PreAbstractSimplicialComplex (Fin nR)} {PR : Set (Fin 3 → Fin nR)} {vR : ιR → Fin nR}
  {T : DiscClosure K₁ P₁ v₁} {T' : DiscClosure K₂ P₂ v₂}
  {S : DiscClosure KS PS vS} {S' : DiscClosure KS' PS' vS'} {R : DiscClosure KR PR vR}
  {LW : PreAbstractSimplicialComplex (Fin mW)} {QW : Set (Fin 4 → Fin mW)}
  {M : PreAbstractSimplicialComplex (Fin mM)}
  {W : RelativeComplex S S' LW QW} {e : Fin nS → Fin n₁} {e' : Fin nS' → Fin n₂}
  {q : Fin n₁ → Fin mM} {q' : Fin n₂ → Fin mM} {g : Fin mW → Fin mM}
  {iR : Fin nR → Fin n₁} {iR' : Fin nR → Fin n₂} {jS : ι' → ι} {jR : ιR → ι}

/-- The vectors of all labelled states applied to their coordinates add up to the identity. -/
theorem sum_insertAt_extractAt (Y : ιR → Center C) [Fintype (LabelledState k C KR)] :
    ∑ x, insertAt k R Y x ∘ₗ extractAt k R Y x = LinearMap.id := by
  refine ext_extractAt k R Y fun w => LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum, LinearMap.id_apply]
  rw [Finset.sum_eq_single w]
  · exact (LinearMap.congr_fun (extractAt_comp_insertAt k R Y rfl) _).trans
      (LinearMap.congr_fun (discTransport_refl k _) _)
  · exact fun x _ hx => LinearMap.congr_fun (extractAt_comp_insertAt_of_ne k R Y hx) _
  · exact fun hw => absurd (Finset.mem_univ w) hw

namespace IsReplacement

/-- **Disjoint unions with the two ends of a relative complex and one further surface are
replacements of one another.** -/
theorem of_union (hT : IsDisjointUnion T S R e iR jS jR)
    (hT' : IsDisjointUnion T' S' R e' iR' jS jR) (hM : IsPushout KS K₁ LW M e W.source q g)
    (hq' : StrictMono q') (he' : ∀ x, q' (e' x) = g (W.target x))
    (hkept : ∀ x, q (iR x) = q' (iR' x)) : IsReplacement W T T' M e e' q q' g := by
  let J : PreAbstractSimplicialComplex (Fin 0) := ⟨∅, fun _ h => h.elim⟩
  have key : ∀ {nA n : ℕ} {A : PreAbstractSimplicialComplex (Fin nA)} {PA : Set (Fin 3 → Fin nA)}
      {vA : ι' → Fin nA} {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
      {v : ι → Fin n} {SA : DiscClosure A PA vA} {U : DiscClosure K P v} {i : Fin nA → Fin n}
      {j : Fin nR → Fin n}, IsDisjointUnion U SA R i j jS jR →
      IsPushout J A KR K Fin.elim0 Fin.elim0 i j := fun {nA n A PA vA K P v SA U i j} hU =>
    { strictMono_left := fun x => x.elim0
      strictMono_right := fun x => x.elim0
      strictMono_inl := hU.left.strictMono
      strictMono_inr := hU.right.strictMono
      image_left_mem := fun _ h => h.elim
      image_right_mem := fun _ h => h.elim
      comp_eq := fun x => x.elim0
      singleton_mem_left := SA.singleton_mem_faces
      singleton_mem_right := R.singleton_mem_faces
      singleton_mem := U.singleton_mem_faces
      faces_iff := fun s => ⟨hU.cover s, by
        rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
        exacts [hU.left.image_mem a ha, hU.right.image_mem b hb]⟩
      common := fun a ha b hb he => by
        obtain ⟨x, hx⟩ := (A.isRelLowerSet_faces ha).1
        obtain ⟨y, -, hy⟩ := Finset.mem_image.1 (he ▸ Finset.mem_image_of_mem i hx)
        exact absurd hy.symm (hU.disjoint x y) }
  refine IsReplacement.of_glued (key hT) (key hT') hM (fun x => x.elim0) hq' he'
    (fun x => (hkept x).symm) fun j => ?_
  obtain ⟨a | a, rfl⟩ := hT.discs.2 j
  · simp only [Sum.elim_inl]
    have h₁ := hT.left.embedding.walk_map (Sum.inr a)
    have h₂ := hT'.left.embedding.walk_map (Sum.inr a)
    refine (congrArg (List.map _) h₁.symm).trans (Eq.trans ?_ (congrArg (List.map _) h₂))
    have hW := congrArg (List.map fun d : Fin mW × Fin mW => (g d.1, g d.2)) (W.disc_sides a)
    simp only [List.map_map] at hW ⊢
    refine Eq.trans (List.map_congr_left fun d _ => ?_)
      (hW.trans (List.map_congr_left fun d _ => ?_))
    · exact Prod.ext (hM.comp_eq _) (hM.comp_eq _)
    · exact Prod.ext (he' _).symm (he' _).symm
  · simp only [Sum.elim_inr]
    have h₁ := hT.right.embedding.walk_map (Sum.inr a)
    have h₂ := hT'.right.embedding.walk_map (Sum.inr a)
    refine (congrArg (List.map _) h₁.symm).trans (Eq.trans ?_ (congrArg (List.map _) h₂))
    simp only [List.map_map]
    exact List.map_congr_left fun d _ => Prod.ext (hkept _) (hkept _)

variable (h : IsReplacement W T T' M e e' q q' g) (hT : IsDisjointUnion T S R e iR jS jR)
  (hT' : IsDisjointUnion T' S' R e' iR' jS jR) (hkept : ∀ x, q (iR x) = q' (iR' x))

/-- The restriction of a labelled state to the kept part. -/
abbrev kept (z : LabelledState k C M) : LabelledState k C KR :=
  (h.first k z).restrict iR hT.right.strictMono hT.right.image_mem k

/-- **A labelled state of the union is one of the relative complex and one of the kept part.** -/
theorem bijective_inner_kept :
    Function.Bijective fun z : LabelledState k C M => (h.inner k z, h.kept k hT z) := by
  constructor
  · intro z z' he
    obtain ⟨he₁, he₂⟩ := Prod.ext_iff.1 he
    have hS := (h.source_pushout.restrict_restrict_eq z).trans
      ((congrArg (fun x : LabelledState k C LW => x.restrict W.source W.source_strictMono
        W.image_source_mem k) he₁).trans (h.source_pushout.restrict_restrict_eq z').symm)
    refine h.source_pushout.restrict_ext (LabelledState.ext' k (funext fun a => ?_) fun t => ?_) he₁
    · obtain ⟨b | b, rfl⟩ := hT.bijective_edge.2 a
      exacts [congrArg (fun x : LabelledState k C KS => x.1 b) hS,
        congrArg (fun x : LabelledState k C KR => x.1 b) he₂]
    · obtain ⟨b | b, rfl⟩ := hT.bijective_triangle.2 t
      exacts [congrArg (fun x : LabelledState k C KS => (x.2 b).val) hS,
        congrArg (fun x : LabelledState k C KR => (x.2 b).val) he₂]
  · rintro ⟨x, y⟩
    let xS := x.restrict W.source W.source_strictMono W.image_source_mem k
    obtain ⟨ℓ, hℓ₁, hℓ₂⟩ := exists_eq_of_bijective_elim hT.bijective_edge
      (N := fun _ => SimpleClass C) xS.1 y.1
    have hx : ℓ ∘ hT.left.mapEdge = xS.1 := funext hℓ₁
    have hy : ℓ ∘ hT.right.mapEdge = y.1 := funext hℓ₂
    obtain ⟨σ, hσ₁, hσ₂⟩ := exists_eq_of_bijective_elim hT.bijective_triangle
      (N := fun t => DiscClosure.State k ℓ t)
      (fun t => (Fin.cast (by rw [← hx]) (xS.2 t) :
        DiscClosure.State k (ℓ ∘ hT.left.mapEdge) t))
      (fun t => (Fin.cast (by rw [← hy]) (y.2 t) :
        DiscClosure.State k (ℓ ∘ hT.right.mapEdge) t))
    obtain ⟨z, hz₁, hz₂⟩ := h.source_pushout.exists_restrict_eq ⟨ℓ, σ⟩ x
      (LabelledState.ext' k hx fun t => congrArg Fin.val (hσ₁ t))
    exact ⟨z, Prod.ext hz₂ ((congrArg (fun u : LabelledState k C K₁ =>
      u.restrict iR hT.right.strictMono hT.right.image_mem k) hz₁).trans
        (LabelledState.ext' k hy fun t => congrArg Fin.val (hσ₂ t)))⟩

include hkept in
/-- **The part of the map at a labelled state is the product of the two parts.** -/
theorem transfer_comp_spaceUnion (Y : ι → Center C) (z : LabelledState k C M) :
    transfer k T T' h.source_pushout.strictMono_inl h.target_pushout.strictMono_inl
        h.source_pushout.image_inl_mem h.target_pushout.image_inl_mem Y
        (discSides_mapEdge_eq T T' h.source_pushout.strictMono_inl
          h.target_pushout.strictMono_inl h.source_pushout.image_inl_mem
          h.target_pushout.image_inl_mem Y h.disc_sides) z ∘ₗ hT.spaceUnion k Y =
      hT'.spaceUnion k Y ∘ₗ TensorProduct.map (W.stateTerm k (Y ∘ jS) (h.inner k z))
        (insertAt k R (Y ∘ jR) (h.kept k hT z) ∘ₗ extractAt k R (Y ∘ jR) (h.kept k hT z)) := by
  have ce := h.source_pushout.comp_eq
  have ce' := h.target_pushout.comp_eq
  have a₁ : ∀ a, ((h.inner k z).1 ∘ W.sourceEdge) a = (h.first k z).1 (hT.left.mapEdge a) :=
    fun a => congrArg z.1 (Subtype.ext (Prod.ext (ce _).symm (ce _).symm))
  have a₂ : ∀ a, (h.kept k hT z).1 a = (h.first k z).1 (hT.right.mapEdge a) := fun _ => rfl
  have b₁ : ∀ a, ((h.inner k z).1 ∘ W.targetEdge) a = (h.second k z).1 (hT'.left.mapEdge a) :=
    fun a => congrArg z.1 (Subtype.ext (Prod.ext (ce' _).symm (ce' _).symm))
  have b₂ : ∀ a, (h.kept k hT z).1 a = (h.second k z).1 (hT'.right.mapEdge a) :=
    fun a => congrArg z.1 (Subtype.ext (Prod.ext (hkept _) (hkept _)))
  have p₁ : ∀ t, (W.sourceState k (h.inner k z) t).val =
      ((h.first k z).2 (hT.left.mapTriangle t)).val := fun t =>
    congrArg (fun u => (z.2 u).val)
      (Subtype.ext (Prod.ext (ce _).symm (Prod.ext (ce _).symm (ce _).symm)))
  have q₁ : ∀ t, (W.targetState k (h.inner k z) t).val =
      ((h.second k z).2 (hT'.left.mapTriangle t)).val := fun t =>
    congrArg (fun u => (z.2 u).val)
      (Subtype.ext (Prod.ext (ce' _).symm (Prod.ext (ce' _).symm (ce' _).symm)))
  have q₂ : ∀ t, ((h.kept k hT z).2 t).val =
      ((h.second k z).2 (hT'.right.mapTriangle t)).val := fun t =>
    congrArg (fun u => (z.2 u).val)
      (Subtype.ext (Prod.ext (hkept _) (Prod.ext (hkept _) (hkept _))))
  refine TensorProduct.ext' fun x₁ x₂ => ?_
  refine (congrArg (fun u => T'.stateInsert k Y _ (h.second k z).2 (discTransport k _ u))
    (LinearMap.congr_fun (hT.stateExtract_union k Y a₁ a₂ p₁ fun _ => rfl) (x₁ ⊗ₜ x₂))).trans ?_
  refine Eq.trans ?_ (hT'.stateInsert_union k Y b₁ b₂ q₁ q₂ _ _).symm
  refine congrArg (T'.stateInsert k Y _ _) ?_
  refine (map_tensorUnion hT.discs _ _ _ _ (fun a => Linear.rightComp k (𝟙_ C) (eqToHom _))
      (fun a => Linear.rightComp k (𝟙_ C) (eqToHom _))
      (fun a => Linear.rightComp k (𝟙_ C) (eqToHom rfl)) (fun a ψ => ?_) (fun a ψ => ?_) _ _).trans
    (congrArg (fun u => hT'.discsUnion k Y b₁ b₂ (_ ⊗ₜ u))
      (LinearMap.congr_fun (discTransport_refl k fun _ => rfl) _))
  all_goals
    exact (Category.assoc _ _ _).trans ((congrArg (ψ ≫ ·) ((eqToHom_trans _ _).trans
      (eqToHom_trans _ _).symm)).trans (Category.assoc _ _ _).symm)

include hkept in
/-- **The map of a replacement in a disjoint union is the map of the relative complex tensored
with the identity of the rest.** -/
theorem partialMap_comp_spaceUnion (Y : ι → Center C)
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
    (D : {D : k // TensorCat.IsGlobalDimension k C D}) [Fintype ι'] :
    h.partialMap k Y r D ∘ₗ hT.spaceUnion k Y =
      hT'.spaceUnion k Y ∘ₗ TensorProduct.map (W.map k (Y ∘ jS) r D) LinearMap.id := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Finite M.OrdEdge := Subtype.finite
  have : Finite M.OrdTriangle := Subtype.finite
  have : Finite LW.OrdEdge := Subtype.finite
  have : Finite LW.OrdTriangle := Subtype.finite
  have : Finite KR.OrdEdge := Subtype.finite
  have : Finite KR.OrdTriangle := Subtype.finite
  let _ : Fintype (LabelledState k C M) := Fintype.ofFinite _
  let _ : Fintype (LabelledState k C LW) := Fintype.ofFinite _
  let _ : Fintype (LabelledState k C KR) := Fintype.ofFinite _
  refine TensorProduct.ext' fun x₁ x₂ => ?_
  rw [IsReplacement.partialMap, finsum_eq_sum_of_fintype, W.map_eq_sum k (Y ∘ jS) r D,
    ← sum_insertAt_extractAt k (R := R) (Y ∘ jR)]
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.sum_apply,
    LinearMap.smul_apply, TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum,
    ← Fintype.sum_prod_type']
  refine Fintype.sum_bijective _
    ((Equiv.prodComm _ _).bijective.comp (h.bijective_inner_kept k hT)) _ _ fun z => ?_
  refine (congrArg (HSMul.hSMul _)
    (LinearMap.congr_fun (h.transfer_comp_spaceUnion k hT hT' hkept Y z) (x₁ ⊗ₜ x₂))).trans ?_
  rw [← TensorProduct.smul_tmul', map_smul]
  rfl

end IsReplacement

end TuraevViro.Excision
