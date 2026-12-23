import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscsOverFibration
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.FactoringDiscs
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.SlicePart
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.DiagonalOverBase
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.OverVertexTerminal

/-!
# Discs in a manifold which is a union of discs

When a framed embedding of discs is onto, the discs over the manifold factoring through it form
the slice over the family of these discs, which has a terminal vertex, and they are final among
all discs over the manifold, as factoring through the discs is a weak equivalence.

## Main definitions

* `Canon.DiscCone.unionPart`

## Main results

* `Canon.DiscCone.isDiagonalEquivalence_of_surjective`

See more: Lurie, *Higher algebra*, Section 5.5.2.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CategoryTheory.SimplicialNerve.HornFilling (pt)
open Canon.coherentNerve (compAt constAt point cubePart cubePartIso partVertex toPart)
open Canon.FramedEmbeddingFamily (base precompConst factoring)

universe u

namespace Canon

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : FramedSubmanifold n E} {c : ℕ}

/-- Composition with given discs of rectilinear families can be cancelled. -/
theorem FramedEmbeddingFamily.precompConst_injective (j : FramedEmbeddingFamily M c 0) {k l : ℕ}
    {f g : RectilinearFamily n (SegalGamma.mk k) (SegalGamma.mk c) l} (hf : f.IsActive)
    (hg : g.IsActive) (h : j.precompConst f hf = j.precompConst g hg) : f = g := by
  have hf' : ∀ i, (BallDiscs.ofRectilinear f).map.toFun i ≠ none := fun i ↦ by
    rw [BallDiscs.map_ofRectilinear]; exact hf i
  have hg' : ∀ i, (BallDiscs.ofRectilinear g).map.toFun i ≠ none := fun i ↦ by
    rw [BallDiscs.map_ofRectilinear]; exact hg i
  exact BallDiscs.ofRectilinear_injective (j.compose_injective hf' hg'
    ((compose_ofRectilinear k j f hf hf').trans
        (h.trans (compose_ofRectilinear k j g hg hg').symm)))

/-- A map isomorphic to a right fibration after a monomorphism of its base is one. -/
theorem isRightFibration_of_isIso_of_mono {K K' S S' : SSet.{0}} {p : K ⟶ S} {q : K' ⟶ S'}
    (i : S ⟶ S') [Mono i] (φ : K ⟶ K') [IsIso φ] (hq : SSet.IsRightFibration_o q)
    (h : φ ≫ q = p ≫ i) : SSet.IsRightFibration_o p := fun l k hk ↦ ⟨fun {f g} sq ↦ by
  have := hq l k hk
  have sq' : CommSq (f ≫ φ) Λ[l + 1, k].ι q (g ≫ i) :=
    ⟨by rw [Category.assoc, h, sq.w_assoc]⟩
  refine CommSq.HasLift.mk' ⟨sq'.lift ≫ inv φ, ?_, (cancel_mono i).1 ?_⟩
  · rw [← Category.assoc, sq'.fac_left, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  · rw [Category.assoc, ← h, Category.assoc, IsIso.inv_hom_id_assoc, sq'.fac_right]⟩

namespace DiscCone

variable (j : FramedEmbeddingFamily M c 0)

theorem comap_eq_comap_base {l : ℕ} (u : C(TopologicalSimplex l, TopologicalSimplex 0)) :
    j.comap u = j.comap (ContinuousMap.const _ base) :=
  congrArg j.comap (ContinuousMap.ext fun _ ↦ Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ _)

/-- The given discs as an arrow to the manifold which can be cancelled. -/
noncomputable def discsSub : coherentNerve.Sub (point (C := DiscCone M) (vertex M none)) where
  obj := DiscCone.of (some (SegalGamma.mk c))
  hom := DiscConeHom.embedding (X := SegalGamma.mk c) j
  injective X L f g h := by
    change DiscConeHom M X.obj (some (SegalGamma.mk c)) L.unop.len at f g
    obtain - | X := X
    · cases f
    cases f with
    | discs f hf =>
      cases g with
      | discs g hg =>
        have e : FramedEmbeddingFamily.precomp (X := X) (Y := SegalGamma.mk c) (j.comap _) f hf =
            FramedEmbeddingFamily.precomp (X := X) (Y := SegalGamma.mk c) (j.comap _) g hg :=
          DiscConeHom.embedding.inj h
        rw [comap_eq_comap_base] at e
        obtain rfl : f = g := j.precompConst_injective (k := X.card) hf hg e
        rfl

theorem compAt_discsSub {X : SegalGamma} {L : SimplexCategoryᵒᵖ}
    (f : RectilinearFamily n X (SegalGamma.mk c) L.unop.len) (hf : f.IsActive) :
    compAt (C := DiscCone M) (X := DiscCone.of (some X)) (Y := (discsSub j).obj)
        (DiscConeHom.discs f hf) (constAt (discsSub j).hom L) =
      DiscConeHom.embedding (j.precompConst (k := X.card) f hf) := by
  show DiscConeHom.embedding (FramedEmbeddingFamily.precomp (X := X) (Y := SegalGamma.mk c)
    (j.comap _) f hf) = _
  rw [comap_eq_comap_base]
  rfl

/-- The discs over the manifold factoring through the given ones. -/
noncomputable def unionPart : (discsOver M).Subcomplex :=
  (coherentNerve.landing (discsSub j)).preimage (toOverVertex M)

/-- The discs factoring through the given ones among the slice simplices which do. -/
noncomputable def unionIncl :
    (unionPart j : SSet.{0}) ⟶ (coherentNerve.landing (discsSub j) : SSet.{0}) :=
  SSet.Subcomplex.fromPreimage _ (toOverVertex M)

theorem isOverApex_of_landing {m : SimplexCategoryᵒᵖ}
    (x : (coherentNerve.landing (discsSub j) : SSet.{0}).obj m) : IsOverApex x.1.1 := by
  refine ⟨(congrArg DiscCone.obj (coherentNerve.point_eq (C := DiscCone M) x.1
    (pt (Fin.last _)) rfl)).symm, fun i ↦ ?_⟩
  let z : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1 + 1))) := ⟨⟨i.castSucc⟩⟩
  let w : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1 + 1))) := ⟨⟨Fin.last _⟩⟩
  let p : (CategoryTheory.nerve (z ⟶ w)).obj (op ⦋0⦌) := ComposableArrows.mk₀
    (CoherentProjection.twoPointPath z w (Fin.le_last _))
  obtain ⟨ψ, -⟩ := x.2 z w (coherentNerve.point_eq (C := DiscCone M) x.1 w rfl) rfl
    (Fin.castSucc_lt_last i).ne (op ⦋0⦌) p
  have ho : ((discsSub j).ofEq (coherentNerve.point_eq (C := DiscCone M) x.1 w rfl)).obj =
      DiscCone.of (some (SegalGamma.mk c)) :=
    coherentNerve.Sub.ofEq_obj _ _
  have key : ∀ {o o' : DiscCone M}, o' = DiscCone.of (some (SegalGamma.mk c)) →
      (o ⟶[SSet.{0}] o').obj (op ⦋0⦌) → o.obj.isSome := by
    rintro o _ rfl ψ
    change DiscConeHom M o.obj (some (SegalGamma.mk c)) 0 at ψ
    obtain - | o := o
    · cases ψ
    · rfl
  exact key ho ψ

theorem isIso_unionIncl : IsIso (unionIncl j) := by
  rw [NatTrans.isIso_iff_isIso_app]
  refine fun m ↦ (isIso_iff_bijective _).2 ⟨fun a b h ↦ Subtype.ext (Subtype.ext
    (congrArg (fun z ↦ z.1.1) h :)), fun x ↦ ?_⟩
  exact ⟨⟨⟨x.1.1, isOverApex_of_landing j x⟩, x.2⟩, rfl⟩

/-- The discs factoring through the given ones form a right fibration over active little discs. -/
theorem isRightFibration_unionPart :
    SSet.IsRightFibration_o ((unionPart j).ι ≫ discsOverForget M) := by
  have := isIso_unionIncl j
  have := coherentNerve.isIso_toPart (discsSub j)
  have hmono : Mono (ofLittleDiscs (n := n) M) := by
    have : ∀ m, Mono ((ofLittleDiscs (n := n) M).app m) := fun m ↦ (mono_iff_injective _).2
      fun a b h ↦ Subtype.ext ((toLittleDiscs_coneSimplexOf a).symm.trans
        ((toLittleDiscs_congr h (isSome_coneSimplexOf a) (isSome_coneSimplexOf b)).trans
          (toLittleDiscs_coneSimplexOf b)))
    exact NatTrans.mono_of_mono_app _
  have : SSet.Quasicategory (SimplicialNerve (ForgetEnrichment SSet.{0} (DiscCone M))) :=
    quasicategory_nerve M
  refine isRightFibration_of_isIso_of_mono (ofLittleDiscs M) (unionIncl j ≫ toPart (discsSub j))
    (SSet.isRightFibration_overVertex_forget (partVertex (discsSub j))) ?_
  exact ((Category.assoc _ _ _).trans
    (congrArg (unionIncl j ≫ ·) (coherentNerve.toPart_comp_forget (discsSub j)))).trans
      ((congrArg ((unionPart j).ι ≫ ·) toOverVertex_forget).trans (Category.assoc _ _ _).symm)

/-- The given discs form a vertex of the discs factoring through them whose inclusion is right
anodyne. -/
theorem exists_rightAnodyne_point :
    ∃ k : (Δ[0] : SSet.{0}) ⟶ (unionPart j : SSet.{0}), SSet.rightAnodyne k ∧
      vertexObj (m := 1) (SSet.yonedaEquiv (k ≫ (unionPart j).ι)).1 0 =
        some (SegalGamma.mk c) := by
  have := isIso_unionIncl j
  have := coherentNerve.isIso_toPart (discsSub j)
  let W := SSet.overVertex.fullSlice (partVertex (discsSub j)) fun _ ↦ True
  have : IsIso W.ι := ⟨SSet.Subcomplex.lift (𝟙 _) fun _ _ _ _ ↦ trivial, rfl, rfl⟩
  let i : (Δ[0] : SSet.{0}) ⟶ (W : SSet.{0}) :=
    SSet.overVertex.idPoint (x := partVertex (discsSub j)) (Q := fun _ ↦ True) trivial
  have : Mono i := by
    have : ∀ m, Mono (i.app m) := fun m ↦ (mono_iff_injective _).2
      fun a b _ ↦ SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
    exact NatTrans.mono_of_mono_app _
  have hi : SSet.rightAnodyne i := by
    rw [← SSet.Subcomplex.toRange_ι i, SSet.rightAnodyne.cancel_left_of_respectsIso]
    exact SSet.overVertex.rightAnodyne_idPoint _
  refine ⟨i ≫ W.ι ≫ inv (toPart (discsSub j)) ≫ inv (unionIncl j), ?_⟩
  refine ⟨(SSet.rightAnodyne.cancel_right_of_respectsIso i _).2 hi, ?_⟩
  let k := i ≫ W.ι ≫ inv (toPart (discsSub j)) ≫ inv (unionIncl j)
  have hk : k ≫ unionIncl j ≫ toPart (discsSub j) = i ≫ W.ι := by simp [k]
  have hv : (toPart (discsSub j)).app _ ((unionIncl j).app _ (SSet.yonedaEquiv k)) =
      SSet.overVertex.idVertex (partVertex (discsSub j)) := by
    refine (congrArg SSet.yonedaEquiv hk).trans ?_
    let p : (W : SSet.{0}) _⦋0⦌ := ⟨_, SSet.overVertex.idVertex_mem (Q := fun _ ↦ True) trivial⟩
    exact congrArg Subtype.val (SSet.yonedaEquiv.apply_symm_apply p)
  exact congrArg (fun v : (nerve M) _⦋0⦌ ↦ (ForgetEnrichment.to SSet.{0} (v.obj ⟨⟨0⟩⟩)).obj)
    (((ConcreteCategory.congr_hom (NatTrans.congr_app
      (coherentNerve.toPart_comp_forget (discsSub j)) _)
        ((unionIncl j).app _ (SSet.yonedaEquiv k))).symm.trans
          (congrArg ((SSet.overVertex.forget _).app _) hv)).trans
            (SSet.overVertex.forget_idVertex _))

variable {j}
  (hj : Function.Surjective fun p : Fin c × Disc n ↦ j.toFun p.1 p.2 base)

include hj in
/-- Over each family of discs the embeddings factoring through discs which are onto are all of
them up to homotopy. -/
theorem isWeakEquivalence_factoring_ι (k : ℕ) : IsWeakEquivalence (factoring k j).ι := by
  have : IsIso (FramedEmbeddingFamily.landing M k
      (Set.range fun p : Fin c × Disc n ↦ j.toFun p.1 p.2 base)).ι := ⟨
    { app := fun _ ↦ ↾fun g ↦ ⟨g, fun _ _ _ ↦ hj _⟩
      naturality := fun _ _ _ ↦ rfl }, rfl, rfl⟩
  rw [← SSet.Subcomplex.homOfLE_ι (FramedEmbeddingFamily.factoring_le_landing k j)]
  exact (FramedEmbeddingFamily.isWeakEquivalence_factoring k j).comp (.of_isIso _)

/-- The maps to the manifold factoring through the given discs. -/
noncomputable def factoringMaps (X : SegalGamma) : (homSpace M (some X) none).Subcomplex :=
  (discsSub j).factorPart (DiscCone.of (some X))

theorem embedding_mem_factoringMaps (X : SegalGamma) (L : SimplexCategoryᵒᵖ)
    (g : FramedEmbeddingFamily M X.card L.unop.len) :
    (DiscConeHom.embedding g : DiscConeHom M (some X) none L.unop.len) ∈
        (factoringMaps (j := j) X).obj L ↔ g ∈ (factoring X.card j).obj L := by
  constructor
  · rintro ⟨ψ, hψ⟩
    change DiscConeHom M (some X) (some (SegalGamma.mk c)) L.unop.len at ψ
    cases ψ with
    | discs f hf =>
      exact ⟨f, hf, (DiscConeHom.embedding.inj ((compAt_discsSub j f hf).symm.trans hψ)).symm⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨DiscConeHom.discs f hf, compAt_discsSub j f hf⟩

include hj in
theorem isWeakEquivalence_factoringMaps (X : SegalGamma) :
    IsWeakEquivalence (factoringMaps (j := j) X).ι := by
  let e : (factoringMaps (j := j) X : SSet.{0}) ⟶ (factoring X.card j : SSet.{0}) :=
    SSet.Subcomplex.lift ((factoringMaps (j := j) X).ι ≫ (embeddingIso X).hom) (by
      rintro L - ⟨⟨f, hf⟩, rfl⟩
      cases f with
      | embedding g => exact (embedding_mem_factoringMaps X L g).1 hf)
  have : IsIso e := by
    rw [NatTrans.isIso_iff_isIso_app]
    refine fun L ↦ (isIso_iff_bijective _).2 ⟨fun a b h ↦ Subtype.ext
      (((embeddingIso (M := M) X).app L).toEquiv.injective (congrArg Subtype.val h)),
      fun g ↦ ⟨⟨DiscConeHom.embedding g.1, (embedding_mem_factoringMaps X L g.1).2 g.2⟩, rfl⟩⟩
  have : IsIso (embeddingIso (M := M) X).hom := (embeddingIso X).isIso_hom
  refine ((IsWeakEquivalence.of_isIso (embeddingIso (M := M) X).hom).comp_iff_left).1 ?_
  have he : (factoringMaps (j := j) X).ι ≫ (embeddingIso X).hom = e ≫ (factoring X.card j).ι := rfl
  rw [he]
  exact (IsWeakEquivalence.of_isIso e).comp (isWeakEquivalence_factoring_ι hj X.card)

theorem kanComplex_factoringMaps (X : SegalGamma) :
    SSet.KanComplex (factoringMaps (j := j) X : SSet.{0}) :=
  @coherentNerve.Sub.kanComplex_factorPart (DiscCone M) _ _ (discsSub j) (DiscCone.of (some X))
    (kanComplex_homSpace M (some X) (some (SegalGamma.mk c)))

/-- The values among the maps of chains in a subcomplex model all values when the subcomplex
models the space. -/
theorem isWeakEquivalence_cubePart_ι {H : SSet.{0}} [SSet.KanComplex H] (P : H.Subcomplex)
    [SSet.KanComplex (P : SSet.{0})] (hP : IsWeakEquivalence P.ι) :
    IsWeakEquivalence (cubePart (P.uliftPart :
      (SSet.uliftFunctor.{u, 0}.obj H).Subcomplex)).ι := by
  have := coherentNerve.kanComplex_uliftPart.{u} P
  have := SSet.kanComplex_uliftFunctor.{u} H
  let e : SSet.uliftFunctor.{u, 0}.obj (P : SSet.{0}) ≅ (P.uliftPart : SSet.{u}) :=
    SSet.uliftSubcomplexIso (Iso.refl _) _ _ fun _ _ ↦ Iff.rfl
  have : IsIso e.inv := e.isIso_inv
  have he : P.uliftPart.ι = e.inv ≫ SSet.uliftFunctor.{u, 0}.map P.ι := rfl
  have hA : IsWeakEquivalence P.uliftPart.ι :=
    he ▸ (IsWeakEquivalence.of_isIso e.inv).comp hP.uliftFunctor_map
  have : IsIso (cubePartIso P.uliftPart).hom := (cubePartIso P.uliftPart).isIso_hom
  exact ((IsWeakEquivalence.of_isIso (cubePartIso P.uliftPart).hom).comp_iff_right).1
    (coherentNerve.IsWeakEquivalence.cubeSpaceMap.{u} (M := (P.uliftPart : SSet.{u})) hA)

theorem mem_unionPart_iff (s : (Δ[0] : SSet.{0}) ⟶ (LittleDiscs.activePart n : SSet.{0}))
    {m : SimplexCategoryᵒᵖ} (z : (SSet.vertexFibre (discsOverForget M) s : SSet.{0}).obj m) :
    z.1 ∈ (unionPart j).obj m ↔ (fibreCubeIso M s).hom.app m z ∈
      (cubePart (factoringMaps (j := j) (fibreIndex s)).uliftPart).obj m :=
  Iff.of_eq (congrArg
    (fun S : SSet.Subcomplex _ ↦ (fibreSliceIso M s).hom.app m z ∈ S.obj m)
    (coherentNerve.landing_preimage_vertexFibre (w := vertex M (some (fibreIndex s)))
      (discsSub j)))

include hj in
/-- Over each family of discs the discs factoring through discs which are onto are all discs over
the manifold up to homotopy. -/
theorem isWeakEquivalence_fibre_unionPart
    (s : (Δ[0] : SSet.{0}) ⟶ (LittleDiscs.activePart n : SSet.{0})) :
    IsWeakEquivalence ((SSet.vertexFibre (discsOverForget M) s).fromPreimage
      (unionPart j).ι) := by
  let F := SSet.vertexFibre (discsOverForget M) s
  let A := (factoringMaps (j := j) (fibreIndex s)).uliftPart
  have := kanComplex_factoringMaps (j := j) (fibreIndex s)
  have := kanComplex_homSpace M (some (fibreIndex s)) none
  have hpart : IsWeakEquivalence (cubePart A).ι :=
    isWeakEquivalence_cubePart_ι _ (isWeakEquivalence_factoringMaps hj _)
  let Φ := fibreCubeIso M s
  let e : (F.preimage (unionPart j).ι : SSet.{0}) ⟶ (cubePart A : SSet.{0}) :=
    SSet.Subcomplex.lift (F.fromPreimage (unionPart j).ι ≫ Φ.hom) (by
      rintro m - ⟨z, rfl⟩
      exact (mem_unionPart_iff s _).1 z.1.2)
  have hΦ : ∀ m, Function.Bijective (Φ.hom.app m) := fun m ↦ (Φ.app m).toEquiv.bijective
  have : IsIso e := by
    rw [NatTrans.isIso_iff_isIso_app]
    refine fun m ↦ (isIso_iff_bijective _).2 ⟨fun a b h ↦ Subtype.ext (Subtype.ext
      (congrArg Subtype.val ((hΦ m).1 (congrArg Subtype.val h)) :)), fun x ↦ ?_⟩
    obtain ⟨z, hz⟩ := (hΦ m).2 x.1
    exact ⟨⟨⟨z.1, (mem_unionPart_iff s z).2 (hz ▸ x.2)⟩, z.2⟩, Subtype.ext hz⟩
  have : IsIso Φ.hom := Φ.isIso_hom
  refine ((IsWeakEquivalence.of_isIso Φ.hom).comp_iff_left).1 ?_
  have he : F.fromPreimage (unionPart j).ι ≫ Φ.hom = e ≫ (cubePart A).ι := rfl
  rw [he]
  exact (IsWeakEquivalence.of_isIso e).comp hpart

include hj in
/-- When the discs are onto, the discs factoring through them are final over active little
discs. -/
theorem isWeakEquivalence_baseChange_unionPart
    (s : (Δ[0] : SSet.{0}) ⟶ (LittleDiscs.activePart n : SSet.{0})) :
    IsWeakEquivalence (SSet.baseChange.map (SSet.coconeSpace_o.apex s)
      (π := (unionPart j).ι ≫ discsOverForget M) (π' := discsOverForget M)
      (unionPart j).ι rfl) := by
  let ω := SSet.coconeSpace_o.apex s
  let b := SSet.coconeSpace_o.constantCocone_apex s
  refine (IsWeakEquivalence.comp_iff_right
    (SSet.coconeSpace_o.isWeakEquivalence_fibreInclusion s (isRightFibration_unionPart j))).1 ?_
  have e : SSet.baseChange.fibreInclusion ω b ((unionPart j).ι ≫ discsOverForget M) ≫
      SSet.baseChange.map ω (π := (unionPart j).ι ≫ discsOverForget M)
        (π' := discsOverForget M) (unionPart j).ι rfl =
      (SSet.vertexFibre (discsOverForget M) s).fromPreimage (unionPart j).ι ≫
        SSet.baseChange.fibreInclusion ω b (discsOverForget M) := rfl
  rw [e]
  exact (isWeakEquivalence_fibre_unionPart hj s).comp
    (SSet.coconeSpace_o.isWeakEquivalence_fibreInclusion s (isRightFibration_discsOverForget M))

/-- In a manifold which is the image of a framed embedding of discs the diagonal of the discs
over it is cofinal over little discs. -/
theorem isDiagonalEquivalence_of_surjective (M : FramedSubmanifold n E) {c : ℕ}
    (j : FramedEmbeddingFamily M c 0)
    (hj : Function.Surjective fun p : Fin c × Disc n ↦ j.toFun p.1 p.2 base) :
    SSet.IsDiagonalEquivalence (discsOverForget M) := by
  refine SSet.IsDiagonalEquivalence.of_final (isRightFibration_discsOverForget M)
    (unionPart j).ι (isWeakEquivalence_baseChange_unionPart hj) ?_
  obtain ⟨k, hk, -⟩ := exists_rightAnodyne_point j
  exact SSet.IsDiagonalEquivalence.of_rightAnodyne_point hk

end DiscCone

end Canon
