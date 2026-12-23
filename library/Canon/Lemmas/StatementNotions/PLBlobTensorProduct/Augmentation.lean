/-
Blob complexes with all fields of the same boundary value identified.
-/
import Canon.Lemmas.StatementNotions.PLBlobChain.DegreeZero
import Canon.Lemmas.StatementNotions.PLBlobs.Whole
import Canon.Lemmas.StatementNotions.PLLocalRelations.SumZero

/-!
# Blob complexes with all fields identified

The local relation `sumZero` identifies all fields with the same boundary value.  Adding up the
coefficients is a chain map from the blob complex to the coefficients.  On a ball, two fields are
homologous if their difference is a local relation; so here any two fields with the same boundary
value are.

## Main results

* `PLBlob.LocalRelations.d_chain_one`: the boundary of a diagram with one blob.
* `PLBlob.LocalRelations.exists_coefficientSum`: the sum of the coefficients.
* `PLBlob.LocalRelations.bd_eq_of_d_eq_sub`: homologous fields have the same boundary value.
* `PLBlob.LocalRelations.exists_d_eq_sub_of_mem`, `PLBlob.LocalRelations.exists_d_eq_sub`: fields on
  a ball.
-/

open CategoryTheory MonoidalCategory Function Opposite

universe w

noncomputable section

/-- A functional on the chains of degree `0` that vanishes on boundaries is a chain map. -/
theorem exists_hom_unit {K : Type w} [CommRing K] {B : ChainComplex (ModuleCat.{w} K) ℕ}
    (f : B.X 0 →ₗ[K] K) (hf : ∀ b : B.X 1, f (B.d 1 0 b) = 0) : ∃ ε : B ⟶ 𝟙_ _,
      (∀ b : B.X 0, f b = 0 ↔ ε.f 0 b = 0) ∧
        ∀ b : B.X 0, f b = 1 → ChainFactorization.unitHom b ≫ ε = 𝟙 _ := by
  refine ⟨HomologicalComplex.mkHomToSingle (ModuleCat.ofHom f) fun i hi => ?_, fun b => ?_,
    fun b hb => ?_⟩
  · obtain rfl : i = 1 := by simpa using hi.symm
    exact ModuleCat.hom_ext (LinearMap.ext hf)
  · rw [HomologicalComplex.mkHomToSingle_f]
    exact (LinearEquiv.map_eq_zero_iff
      (HomologicalComplex.singleObjXSelf (.down ℕ) 0 (ModuleCat.of K K)).symm.toLinearEquiv).symm
  · refine HomologicalComplex.from_single_hom_ext ?_
    rw [HomologicalComplex.comp_f, ChainFactorization.unitHom,
      HomologicalComplex.mkHomFromSingle_f, HomologicalComplex.mkHomToSingle_f, Category.assoc]
    have h : ModuleCat.ofHom (LinearMap.toSpanSingleton K (B.X 0) b) ≫ ModuleCat.ofHom f =
        𝟙 (ModuleCat.of K K) := ModuleCat.hom_ext (LinearMap.ext_ring (by simpa using hb))
    refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) h).trans (Category.id_comp _)))).trans ?_
    exact Iso.hom_inv_id _

namespace PLBlob.LocalRelations

open SystemOfFields SignedTuples

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [CommRing K] {X : Manifold (n + 1)}

section

variable {U : LocalRelations S K} {C : Set (S.Field X.boundary)}

/-- Without blobs there are no labels. -/
theorem chain_zero (B : Fin 0 ↪ Blob X) (x : S.Field X) (v : ∀ b : Blob X, S.Field b.ball →₀ K) :
    U.chain C B x v = U.chain C .ofIsEmpty x 0 := by
  obtain rfl := Subsingleton.elim B .ofIsEmpty
  exact chain_congr finZeroElim

/-- The boundary of a diagram with one blob. -/
theorem d_chain_one {B : Fin 1 ↪ Blob X} {x : S.Field X} {v : ∀ b : Blob X, S.Field b.ball →₀ K}
    (hx : U.IsDiagram C (entries B) x v) : (U.blobComplex C).d 1 0 (U.chain C B x v) =
      (v (B 0)).sum fun e c => c • U.chain C .ofIsEmpty (S.replace (B 0) e x) 0 := by
  have hB (b) (hb : b ∈ entries B) : b = B 0 := by
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hb
    exact congrArg B (Subsingleton.elim i 0)
  refine congr($(complex_d (U.labels C) 0) _).trans ((boundary_gen_diagram hx).trans ?_)
  rw [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul]
  refine (congrArg _ (if_pos ⟨⟨Finset.mem_map_of_mem B (Finset.mem_univ 0), fun b hb _ =>
    (hB b hb).ge⟩, fun b hb => by simpa using hb.1⟩)).trans ((map_finsuppSum _ _ _).trans ?_)
  exact Finsupp.sum_congr fun e _ => (map_smul _ _ _).trans (congrArg _ (chain_zero _ _ _))

end

/-- Sums of coefficients that are **weighted by the boundary values** vanish on boundaries. -/
theorem exists_weightedSum (C : Set (S.Field X.boundary)) (f : S.Field X.boundary → K) :
    ∃ ε : ((sumZero S K).blobComplex C).X 0 →ₗ[K] K,
      (∀ z : ((sumZero S K).blobComplex C).X 1, ε (((sumZero S K).blobComplex C).d 1 0 z) = 0) ∧
        ∀ B x v, S.bd x ∈ C → ε ((sumZero S K).chain C B x v) = f (S.bd x) := by
  obtain ⟨e, he⟩ := exists_zero_equiv (sumZero S K) C
  let ε : ((sumZero S K).blobComplex C).X 0 →ₗ[K] K :=
    Finsupp.linearCombination K (fun x => f (S.bd x.1)) ∘ₗ e.toLinearMap
  have h0 (B : Fin 0 ↪ Blob X) (x v) (hx : S.bd x ∈ C) :
      ε ((sumZero S K).chain C B x v) = f (S.bd x) :=
    (congrArg _ (he B ⟨x, hx⟩ v)).trans ((Finsupp.linearCombination_single ..).trans (one_smul ..))
  suffices ε ∘ₗ (((sumZero S K).blobComplex C).d 1 0).hom = 0 from
    ⟨ε, LinearMap.congr_fun this, h0⟩
  refine chains_hom_ext fun B x v hx => (congrArg ε (d_chain_one hx)).trans ?_
  have hmin : Minimal (· ∈ entries B) (B 0) :=
    ⟨Finset.mem_map_of_mem B (Finset.mem_univ 0), fun b hb _ => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hb
      exact (congrArg B (Subsingleton.elim i 0)).ge⟩
  have hsum : (v (B 0)).sum (fun _ c => c * 1) = 0 :=
    (Finsupp.linearCombination_apply K (v (B 0))).symm.trans (hx.2 _ hmin).2
  refine (map_finsuppSum _ _ _).trans ((Finsupp.sum_congr fun y _ => ?_).trans
    ((Finsupp.sum_mul (f (S.bd x)) (v (B 0))).symm.trans
      ((congrArg (· * _) hsum).trans (zero_mul _))))
  rw [map_smul, h0 _ _ _ ((bd_replace (B 0) y x).symm ▸ hx.1.2), bd_replace, mul_one, smul_eq_mul]

variable (K) in
/-- **Adding up the coefficients** is a chain map. -/
theorem exists_coefficientSum (C : Set (S.Field X.boundary)) :
    ∃ ε : (sumZero S K).blobComplex C ⟶ 𝟙_ _,
      ∀ x, S.bd x ∈ C → (sumZero S K).ofField C x ≫ ε = 𝟙 _ := by
  obtain ⟨ε₀, hd, h⟩ := exists_weightedSum (K := K) C 1
  obtain ⟨ε, -, hε⟩ := exists_hom_unit ε₀ hd
  exact ⟨ε, fun x hx => hε _ (h _ x _ hx)⟩

/-- Homologous fields have the **same boundary value**. -/
theorem bd_eq_of_d_eq_sub [Nontrivial K] {C : Set (S.Field X.boundary)} {x y : S.Field X}
    (hx : S.bd x ∈ C) (hy : S.bd y ∈ C) {z : ((sumZero S K).blobComplex C).X 1}
    (hz : ((sumZero S K).blobComplex C).d 1 0 z =
      (sumZero S K).chain C .ofIsEmpty x 0 - (sumZero S K).chain C .ofIsEmpty y 0) :
    S.bd x = S.bd y := by
  classical
  obtain ⟨ε, hd, h⟩ := exists_weightedSum (K := K) C (Pi.single (S.bd x) 1)
  have := (congrArg ε hz).symm.trans (hd z)
  rw [map_sub, h _ _ _ hx, h _ _ _ hy, Pi.single_eq_same, sub_eq_zero] at this
  exact of_not_not fun hne => one_ne_zero (this.trans (Pi.single_eq_of_ne (Ne.symm hne) 1))

/-- On a ball, two fields are **homologous** if their difference is a local relation. -/
theorem exists_d_eq_sub_of_mem {U : LocalRelations S K} {hX : X.IsBall}
    {C : Set (S.Field X.boundary)} {x y : S.Field X} (hxy : S.bd x = S.bd y) (hx : S.bd x ∈ C)
    (h : .single x 1 - .single y 1 ∈ U.rel X hX (S.bd x)) : ∃ z, (U.blobComplex C).d 1 0 z =
      U.chain C .ofIsEmpty x 0 - U.chain C .ofIsEmpty y 0 := by
  obtain ⟨D, e, he⟩ := Blob.exists_whole hX
  let B : Fin 1 ↪ Blob X := ⟨fun _ => D, fun _ _ _ => Subsingleton.elim _ _⟩
  have hD (b) (hb : b ∈ entries B) : b = D := by
    obtain ⟨_, -, rfl⟩ := Finset.mem_map.1 hb
    rfl
  have hmin : Minimal (· ∈ entries B) D :=
    ⟨Finset.mem_map_of_mem B (Finset.mem_univ 0), fun b hb _ => (hD b hb).ge⟩
  have hres (x : S.Field X) : S.restrict D x = S.map e.symm x :=
    restrict_eq (he ▸ S.restricts_map_symm e.symm x)
  have hcut (x : S.Field X) : S.IsCut (entries B) x :=
    IsCut.of_whole (P := ∅) he (fun b hb => .inl (hD b hb))
      ⟨X, .homeo (.refl _), x, S.restricts_id x, by simp⟩
  have hbd : S.bd (S.restrict D y) = S.bd (S.restrict D x) := by
    rw [hres, hres, S.bd_map, S.bd_map, hxy]
  let v (b : Blob X) : S.Field b.ball →₀ K :=
    .single (S.restrict b x) 1 - .single (S.restrict b y) 1
  have hB : U.IsDiagram C (entries B) x v := ⟨⟨hcut x, hx⟩, fun t ht => by
    obtain rfl := hD t ht.1
    have h' : v t = Finsupp.lmapDomain K K (S.map e.symm) (.single x 1 - .single y 1) := by
      rw [map_sub, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
        Finsupp.mapDomain_single, ← hres, ← hres]
    rw [h', relOn, hres, S.bd_map, ← U.map_rel hX _ e.symm]
    exact Submodule.mem_map_of_mem h⟩
  have hy : S.replace D (S.restrict D y) x = y := by
    have h := (hcut x).restrict_replace_self hmin hbd.symm
    rw [hres, hres] at h
    have := congrArg (S.map e) h
    rwa [S.map_map_symm, S.map_map_symm, ← hres] at this
  refine ⟨U.chain C B x v, (d_chain_one hB).trans ?_⟩
  let c (z : S.Field X) : (U.blobComplex C).X 0 := U.chain C .ofIsEmpty z 0
  have hc (f : S.Field D.ball) : (Finsupp.single f (1 : K)).sum (fun f a =>
      a • c (S.replace D f x)) = c (S.replace D f x) := by
    simp
  refine (Finsupp.sum_sub_index fun _ _ _ => sub_smul ..).trans (congrArg₂ _ ?_ ?_)
  · exact (hc _).trans (congrArg c ((hcut x).replace_restrict_self hmin))
  · exact (hc _).trans (congrArg c hy)

/-- On a ball, any two fields with the same boundary value are **homologous**. -/
theorem exists_d_eq_sub (hX : X.IsBall) {C : Set (S.Field X.boundary)} {x y : S.Field X}
    (hxy : S.bd x = S.bd y) (hx : S.bd x ∈ C) : ∃ z, ((sumZero S K).blobComplex C).d 1 0 z =
      (sumZero S K).chain C .ofIsEmpty x 0 - (sumZero S K).chain C .ofIsEmpty y 0 :=
  exists_d_eq_sub_of_mem (hX := hX) hxy hx ⟨sub_mem (Finsupp.single_mem_supported K _ rfl)
    (Finsupp.single_mem_supported K _ hxy.symm), by simp [LinearMap.mem_ker]⟩

/-- On a ball, all chains of degree `0` are homologous to multiples of one field. -/
theorem exists_d_eq_sub_smul (hX : X.IsBall) {C : Set (S.Field X.boundary)} (hC : ∃! c, c ∈ C)
    {x : S.Field X} (hx : S.bd x ∈ C) (z : ((sumZero S K).blobComplex C).X 0) :
    ∃ (k : K) (y : _), ((sumZero S K).blobComplex C).d 1 0 y =
      z - k • (sumZero S K).chain C .ofIsEmpty x 0 := by
  let b : ((sumZero S K).blobComplex C).X 0 := (sumZero S K).chain C .ofIsEmpty x 0
  let N := LinearMap.range (((sumZero S K).blobComplex C).d 1 0).hom ⊔ K ∙ b
  have hN (y : S.Field X) (hy : S.bd y ∈ C) :
      (sumZero S K).chain C (m := 0) .ofIsEmpty y 0 ∈ N := by
    obtain ⟨w, hw⟩ := exists_d_eq_sub (K := K) hX (hC.unique hy hx) hy
    rw [← sub_add_cancel (chain _ _ _ y 0) b]
    exact add_mem (Submodule.mem_sup_left ⟨w, hw⟩)
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self b))
  have hz : z ∈ N := (Submodule.Quotient.mk_eq_zero N).1 <| LinearMap.congr_fun
    (chains_hom_ext (f := N.mkQ) (g := 0) fun B y v hy =>
      (Submodule.Quotient.mk_eq_zero N).2 (chain_zero B y v ▸ hN y hy.1.2)) z
  obtain ⟨_, ⟨y, rfl⟩, _, hu, rfl⟩ := Submodule.mem_sup.1 hz
  obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.1 hu
  exact ⟨k, y, (add_sub_cancel_right _ _).symm⟩

end PLBlob.LocalRelations

end
