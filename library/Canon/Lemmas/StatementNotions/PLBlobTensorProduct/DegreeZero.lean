/-
The homology of degree zero of a tensor product of modules of blob complexes.
-/
import Canon.Lemmas.FurtherProofs.BlobGluing.StretchedGluing
import Canon.Lemmas.StatementNotions.AInfinityTensorProduct.OneCut
import Canon.Lemmas.StatementNotions.OneBall.Affine
import Canon.Lemmas.StatementNotions.PLBlobTensorProduct.Augmentation
import Canon.Lemmas.StatementNotions.PLBlobTensorProduct.Points

/-!
# The homology of degree zero of a tensor product

Let all fields with the same boundary value be identified, and let every field on a boundary extend.
If `M` and `M'` with collars are balls, then the tensor product of their modules of blob complexes
has one-dimensional homology of degree `0`.

## Main results

* `PLBlob.LocalRelations.finrank_homology_tensorProduct`
-/

open CategoryTheory MonoidalCategory Limits Set

universe w

noncomputable section

namespace PLBlob.LocalRelations

open SystemOfFields BlobCategory AInfinityCategory FieldTheoryResults.BlobAction StatementNotions.ChainPairing
  ChainFactorization

variable {n : ℕ} {S : SystemOfFields (n + 1)}

/-- The value of a gluing map on two fields. -/
theorem IsGluingMap.exists_pairing {K : Type w} [CommRing K] {U : LocalRelations S K}
    {X X' W : Manifold (n + 1)} {C : Set (S.Field X.boundary)} {C' : Set (S.Field X'.boundary)}
    {D : Set (S.Field W.boundary)} {i : X → W} {i' : X' → W}
    {m : U.blobComplex C ⊗ U.blobComplex C' ⟶ U.blobComplex D} (hm : U.IsGluingMap i i' m)
    {x : S.Field X} {y : S.Field X'} (hx : S.bd x ∈ C) (hy : S.bd y ∈ C') :
    ∃ w, S.bd w ∈ D ∧ pairing m (zero_add 0) (U.chain C .ofIsEmpty x 0)
      (U.chain C' .ofIsEmpty y 0) = U.chain D .ofIsEmpty w 0 := by
  obtain ⟨A, w, -, -, -, -, hw, h⟩ := hm.exists_chain (zero_add 0)
    (isDiagram_of_bd_mem .ofIsEmpty hx 0) (isDiagram_of_bd_mem .ofIsEmpty hy 0)
  exact ⟨w, hw.1.2, h.trans (chain_zero A w _)⟩

section

variable {M : Manifold (n + 1)} {Y : Manifold n} {p : BoundaryPart M Y}

theorem isBall_right (h : (p.collar .unit 0 (.inl rfl)).IsBall) (J : OneBall) :
    (p.collar J J.1.fst (.inl rfl)).IsBall := by
  obtain ⟨f⟩ := OneBall.nonempty_hom J .unit
  exact h.elim fun e => ⟨(p.rightHomeo f).trans e⟩

theorem isBall_left (h : (p.collar .unit 1 (.inr rfl)).IsBall) (J : OneBall) :
    (p.collar J J.1.snd (.inr rfl)).IsBall := by
  obtain ⟨f⟩ := OneBall.nonempty_hom J .unit
  exact h.elim fun e => ⟨(p.leftHomeo f).trans e⟩

end

variable {K : Type w} [Field K] {M M' W : Manifold (n + 1)} {Y : Manifold n}
  {G : GluedAlong M M' Y W} {d : S.Field Y.bdry} {r : S.Field G.left.rest}
  {r' : S.Field G.right.rest} {A : (sumZero S K).BlobCategory d} (R : A.RightModule G.left r)
  (L : A.LeftModule G.right r') {ι : Y.bdry → G.left.rest}
  (hι : ∀ y, G.left.restIncl (ι y) = G.left.incl (Y.bdryIncl y)) (hr : S.Restricts ι r d)
  {ι' : Y.bdry → G.right.rest}
  (hι' : ∀ y, G.right.restIncl (ι' y) = G.right.incl (Y.bdryIncl y)) (hr' : S.Restricts ι' r' d)
  (hS : ∀ X : Manifold (n + 1), Function.Surjective (S.bd : S.Field X → S.Field X.boundary))
  (hM : (G.left.collar .unit 0 (.inl rfl)).IsBall)
  (hM' : (G.right.collar .unit 1 (.inr rfl)).IsBall)

include hι hr hι' hr' hS hM hM'

/-- A functional on the tensor product is zero if it is zero on the pieces of one cut. -/
theorem eq_zero_of_cut {f : AInfinityCategory.tensorProduct R.toRightModule L.toLeftModule ⟶ 𝟙_ _}
    {u : Ioo (0 : ℝ) 1 × {x : S.Field Y // S.Restricts Y.bdryIncl x d}}
    (hu : cut R.toRightModule L.toLeftModule u ≫ f = 0) : f = 0 := by
  have hl (x : {x : S.Field Y // S.Restricts Y.bdryIncl x d}) (J) :=
    existsUnique_collar_right (J := J) G.left hι hr x.2 (by omega)
  have hl' (x : {x : S.Field Y // S.Restricts Y.bdryIncl x d}) (J) :=
    existsUnique_collar_left (J := J) G.right hι' hr' x.2 (by omega)
  have key (u v : Ioo (0 : ℝ) 1 × {x : S.Field Y // S.Restricts Y.bdryIncl x d})
      (h : u.1 < v.1) : cut R.toRightModule L.toLeftModule u ≫ f = 0 ↔
        cut R.toRightModule L.toLeftModule v ≫ f = 0 := by
    obtain ⟨c, hx, -⟩ := hl u.2 (.mk u.1.2.1)
    obtain ⟨x, rfl⟩ := hS _ c
    obtain ⟨c, hz, -⟩ := existsUnique_cylinder (J := .mk h) u.2.2 v.2.2 (by omega)
    obtain ⟨z, rfl⟩ := hS _ c
    obtain ⟨c, hy, -⟩ := hl' v.2 (.mk v.1.2.2)
    obtain ⟨y, rfl⟩ := hS _ c
    obtain ⟨s, hs, hs'⟩ := (R.isGluingMap_act u.2 v.2 u.1.2.1 h).exists_pairing hx hz
    obtain ⟨t, ht, ht'⟩ := (L.isGluingMap_act u.2 v.2 h v.1.2.2).exists_pairing hz hy
    have e := (assoc_iff _ _ _ _).1 (act_cut_comp R.toRightModule L.toLeftModule
      (fun _ => isZero_unit_X K) f h) (p := 0) (q := 0) (r := 0) (n := 0) (zero_add 0) (zero_add 0)
        ((sumZero S K).chain _ .ofIsEmpty x 0) ((sumZero S K).chain _ .ofIsEmpty z 0)
        ((sumZero S K).chain _ .ofIsEmpty y 0)
    replace e : pairing (cut R.toRightModule L.toLeftModule v ≫ f) (zero_add 0)
        ((sumZero S K).chain _ .ofIsEmpty s 0) ((sumZero S K).chain _ .ofIsEmpty y 0) =
      pairing (cut R.toRightModule L.toLeftModule u ≫ f) (zero_add 0)
        ((sumZero S K).chain _ .ofIsEmpty x 0) ((sumZero S K).chain _ .ofIsEmpty t 0) :=
      (congrArg (fun s => pairing _ (zero_add 0) s _) hs'.symm).trans
        (e.trans (congrArg (fun t => pairing _ (zero_add 0) _ t) ht'))
    exact (eq_zero_iff_pairing (exists_d_eq_sub_smul (isBall_right hM _) (hl _ _) hx)
      (exists_d_eq_sub_smul (isBall_left hM' _) (hl' _ _) ht)).trans <|
        (iff_of_eq (congrArg (· = 0) e.symm)).trans (eq_zero_iff_pairing
          (exists_d_eq_sub_smul (isBall_right hM _) (hl _ _) hs)
          (exists_d_eq_sub_smul (isBall_left hM' _) (hl' _ _) hy)).symm
  refine hom_ext_of_isZero _ _ (fun _ => isZero_unit_X K) fun v => ?_
  obtain ⟨t, ht, ht'⟩ := exists_between (max_lt u.1.2.2 v.1.2.2)
  let w : Ioo (0 : ℝ) 1 × {x : S.Field Y // S.Restricts Y.bdryIncl x d} :=
    (⟨t, u.1.2.1.trans ((le_max_left _ _).trans_lt ht), ht'⟩, u.2)
  rw [comp_zero]
  exact (key v w ((le_max_right _ _).trans_lt ht)).2
    ((key u w ((le_max_left _ _).trans_lt ht)).1 hu)

open FurtherProofs.BlobGluing FieldTheoryResults.BlobGluing in
/-- **The homology of degree zero** is one-dimensional. -/
theorem finrank_homology_tensorProduct (x₀ : {x : S.Field Y // S.Restricts Y.bdryIncl x d}) :
    Module.finrank K ((AInfinityCategory.tensorProduct R.toRightModule L.toLeftModule).homology 0) =
      1 := by
  let u : Ioo (0 : ℝ) 1 × {x : S.Field Y // S.Restricts Y.bdryIncl x d} :=
    (⟨2⁻¹, by norm_num, by norm_num⟩, x₀)
  have hl := existsUnique_collar_right (J := .mk u.1.2.1) G.left hι hr x₀.2 (by omega)
  have hl' := existsUnique_collar_left (J := .mk u.1.2.2) G.right hι' hr' x₀.2 (by omega)
  obtain ⟨c, hx, -⟩ := id hl
  obtain ⟨x, rfl⟩ := hS _ c
  obtain ⟨c, hy, -⟩ := id hl'
  obtain ⟨y, rfl⟩ := hS _ c
  let T := AInfinityCategory.tensorProduct R.toRightModule L.toLeftModule
  let b : T.X 0 := pairing (cut R.toRightModule L.toLeftModule u) (zero_add 0)
    ((sumZero S K).chain _ .ofIsEmpty x 0) ((sumZero S K).chain _ .ofIsEmpty y 0)
  refine finrank_homology_eq_one_iff.2 ⟨b, ?_, fun z => ?_⟩
  · obtain ⟨m, hm, ht⟩ := exists_gluingMaps_stretch R L
    obtain ⟨ε, hε⟩ := exists_coefficientSum K (G.stretchConditions r r' d)
    obtain ⟨s, hs, hs'⟩ := (hm u).exists_pairing hx hy
    let φ := hocolimDesc (decompositionCocone R.toRightModule L.toLeftModule m ht)
    have hb : φ.f 0 b = (sumZero S K).chain _ .ofIsEmpty s 0 := by
      rw [← hs', ← cut_desc R.toRightModule L.toLeftModule m ht u]
      rfl
    exact d_ne_of_unitHom (φ := φ ≫ ε) ((unitHom_comp _ _).trans
      ((congrArg (fun b => unitHom (ε.f 0 b)) hb).trans ((unitHom_comp _ _).symm.trans (hε s hs))))
  · by_contra! h
    let N := LinearMap.range (T.d 1 0).hom ⊔ K ∙ b
    have hz : z ∉ N := fun hz => by
      obtain ⟨_, ⟨y, rfl⟩, _, hu, rfl⟩ := Submodule.mem_sup.1 hz
      obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.1 hu
      exact h k y (add_sub_cancel_right _ _).symm
    obtain ⟨f, hf, hN⟩ := N.exists_le_ker_of_notMem hz
    obtain ⟨ε, hε, -⟩ := exists_hom_unit f fun y => hN (Submodule.mem_sup_left ⟨y, rfl⟩)
    have h0 : ε = 0 := eq_zero_of_cut R L hι hr hι' hr' hS hM hM' (u := u) <|
      (eq_zero_iff_pairing (exists_d_eq_sub_smul (isBall_right hM _) hl hx)
        (exists_d_eq_sub_smul (isBall_left hM' _) hl' hy)).2
          ((hε b).1 (hN (Submodule.mem_sup_right (Submodule.mem_span_singleton_self b))))
    exact hf ((hε z).2 (by rw [h0]; rfl))

end PLBlob.LocalRelations

end
