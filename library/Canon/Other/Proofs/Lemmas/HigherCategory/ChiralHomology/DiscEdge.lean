import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Descent.Colimit
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Descent.LandedSlice
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscsInUnion
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.InvertibleDiagram

/-!
# Chiral homology of a disc

A chiral homology extension sends a disc inside an open subset which is the image of a disc to an
equivalence: such a subset has a final vertex among the discs over it, so its colimit cocone is
an equivalence there, and all single discs in it are joined by paths of framed embeddings.

## Main results

* `Canon.DiscAlgebra.IsChiralHomologyExtension.isEquivalenceEdge_disc`

See more: Lurie, *Higher algebra*, Section 5.5.2.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial TopologicalSpace
open Canon.FramedEmbeddingFamily (base factoring toFactoring)

universe u

namespace SSet

/-- The leg of a colimit cylinder over a point is an equivalence. -/
theorem IsColimitCylinder.isEquivalenceEdge_leg_of_isTerminal {K X : SSet.{u}} [Quasicategory X]
    (hK : Limits.IsTerminal K) {k : K ⊗ Δ[1] ⟶ X} {z : X _⦋0⦌} (hk : IsColimitCylinder k z)
    (x : K _⦋0⦌) : IsEquivalenceEdge_o (Edge.mk' (leg k x)) := by
  have hu : ∀ {m : SimplexCategoryᵒᵖ} (a b : K.obj m), a = b := fun {m} a b ↦
    yonedaEquiv.symm.injective (hK.hom_ext _ _)
  refine hk.isEquivalenceEdge_leg ?_ (fun y ↦ ?_) (fun e ↦ ?_) x
  · have := Limits.isIso_of_isTerminal hK Limits.terminalIsTerminal (Limits.terminal.from K)
    exact Canon.IsWeakEquivalence.of_isIso _
  · refine ⟨const y, Homotopy.ofCylinder (const y) (comp_const _ _) (comp_const _ _), rfl,
      isColimitCocone_ofHomotopy_of_isTerminal hK _ x ?_⟩
    refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_ (isEquivalenceEdge_σ y)
    exact congrArg (fun g ↦ X.map g y) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
  · rw [hu e (K.σ 0 x)]
    refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_
      (isEquivalenceEdge_σ ((ι₀ ≫ k).app (op ⦋0⦌) x))
    exact (σ_naturality_apply _ _ _).symm

end SSet

namespace Canon

/-- An edge of a coherent nerve is the edge of a vertex of maps between its ends. -/
theorem exists_coherentEdge_eq {C : Type u} [EnrichedCategory SSet.{0} C] {A B : C}
    (σ : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj (op ⦋1⦌))
    (h₀ : σ.obj ⟨⟨0⟩⟩ = ForgetEnrichment.of SSet.{0} A)
    (h₁ : σ.obj ⟨⟨1⟩⟩ = ForgetEnrichment.of SSet.{0} B) :
    ∃ a : (A ⟶[SSet.{0}] B).obj (op ⦋0⦌), coherentEdge a = σ := by
  obtain rfl : A = ForgetEnrichment.to SSet.{0} (σ.obj ⟨⟨0⟩⟩) :=
    (congrArg (ForgetEnrichment.to SSet.{0}) h₀).symm
  obtain rfl : B = ForgetEnrichment.to SSet.{0} (σ.obj ⟨⟨1⟩⟩) :=
    (congrArg (ForgetEnrichment.to SSet.{0}) h₁).symm
  exact ⟨edgeMap σ, edge_ext rfl rfl (heq_of_eq (edgeMap_coherentEdge _))⟩

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : FramedSubmanifold n E}

namespace RectilinearFamily

variable {l : ℕ}

/-- One disc in the disc, reached from the identity along a time. -/
noncomputable def fromId (f : RectilinearFamily n (SegalGamma.mk 1) (SegalGamma.mk 1) 0)
    (τ : C(TopologicalSimplex l, unitInterval)) :
    RectilinearFamily n (SegalGamma.mk 1) (SegalGamma.mk 1) l where
  map := 𝟙 _
  centre i := ⟨fun s ↦ (τ s : ℝ) • f.centre i base, by fun_prop⟩
  radius i := ⟨fun s ↦ (1 - τ s) + (τ s : ℝ) * f.radius i base, by fun_prop⟩
  radius_pos i s := by
    rcases (τ s).2.1.eq_or_lt with h | h
    · simp [← h]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 (τ s).2.2) (mul_pos h (f.radius_pos i base))
  inside i s _ := by
    rcases hm : f.map.toFun i with - | b
    · simp [f.centre_of_none i hm, f.radius_of_none i hm]
    · have h := mul_le_mul_of_nonneg_left
        (f.inside i base (by rw [hm]; exact Option.some_ne_none _)) (τ s).2.1
      show ‖(τ s : ℝ) • f.centre i base‖ + ((1 - τ s) + (τ s : ℝ) * f.radius i base) ≤ 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (τ s).2.1]
      linarith
  separated a b _ h _ _ := absurd (Subsingleton.elim (α := Fin 1) a b) h
  centre_of_none _ h := (Option.some_ne_none _ h).elim
  radius_of_none _ h := (Option.some_ne_none _ h).elim
  radius_of_dim_zero h i := ContinuousMap.ext fun s ↦ by
    simp [f.radius_of_dim_zero h i]

theorem isActive_fromId (f : RectilinearFamily n (SegalGamma.mk 1) (SegalGamma.mk 1) 0)
    (τ : C(TopologicalSimplex l, unitInterval)) : (f.fromId τ).IsActive :=
  fun _ ↦ Option.some_ne_none _

theorem fromId_zero (f : RectilinearFamily n (SegalGamma.mk 1) (SegalGamma.mk 1) 0) :
    f.fromId (ContinuousMap.const _ (0 : unitInterval)) = id n (SegalGamma.mk 1) l :=
  RectilinearFamily.ext rfl (funext fun i ↦ ContinuousMap.ext fun s ↦ by simp [fromId, id])
    (funext fun i ↦ ContinuousMap.ext fun s ↦ by simp [fromId, id])

theorem fromId_one {f : RectilinearFamily n (SegalGamma.mk 1) (SegalGamma.mk 1) 0}
    (hf : f.IsActive) : f.fromId (ContinuousMap.const _ (1 : unitInterval)) = f := by
  refine RectilinearFamily.ext ?_ (funext fun i ↦ ContinuousMap.ext fun s ↦ ?_)
    (funext fun i ↦ ContinuousMap.ext fun s ↦ ?_)
  · refine SegalGamma.hom_ext fun i ↦ ?_
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (hf i)
    exact (congrArg some (Subsingleton.elim (α := Fin 1) i b)).trans hb.symm
  all_goals
    obtain rfl : s = base := Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ _
    simp [fromId]

end RectilinearFamily

open FramedEmbeddingFamily in
/-- In a manifold which is the image of a disc any two framed discs are joined by a path. -/
theorem FramedEmbeddingFamily.nonempty_edge_of_surjective {j : FramedEmbeddingFamily M 1 0}
    (hj : Function.Surjective fun p : Fin 1 × Disc n ↦ j.toFun p.1 p.2 base)
    (g g' : (space M 1) _⦋0⦌) : Nonempty (SSet.Edge g g') := by
  have hw := DiscCone.isWeakEquivalence_factoring_ι hj 1
  let x₀ : (space M 1) _⦋0⦌ :=
    j.precompConst (k := 1) (RectilinearFamily.id n (SegalGamma.mk 1) 0)
      (RectilinearFamily.isActive_id _)
  have key : ∀ g : (space M 1) _⦋0⦌, SSet.π₀.mk g = SSet.π₀.mk x₀ := by
    intro g
    obtain ⟨c, hc⟩ := hw.bijective_mapπ₀.2 (SSet.π₀.mk g)
    obtain ⟨⟨y, f, hf, rfl⟩, rfl⟩ := c.mk_surjective
    let e : (Δ[1] : SSet.{0}) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 _)
    let P : (BallDiscs.rectilinearSpace n (SegalGamma.mk 1) (SegalGamma.mk 1) IsActiveMap) _⦋1⦌ :=
      ⟨f.fromId (Bordism.edgeParam e), f.isActive_fromId _⟩
    have hend : ∀ (a : Fin 2) (v : Fin 2), (∀ i : Fin 1, Fin.succAbove a i = v) →
        ∀ w : unitInterval, (w : ℝ) = (v : ℕ) →
        (BallDiscs.rectilinearSpace n (SegalGamma.mk 1) (SegalGamma.mk 1) IsActiveMap).δ a P =
          ⟨f.fromId (ContinuousMap.const _ w), f.isActive_fromId _⟩ := by
      intro a v hv w hw
      refine Subtype.ext ?_
      show f.fromId ((Bordism.edgeParam e).comp (TopologicalSimplex.map (SimplexCategory.δ a))) = _
      refine congrArg f.fromId ?_
      refine (Bordism.edgeParam_map (SimplexCategory.δ a).op e).symm.trans
        (ContinuousMap.ext fun s ↦ Subtype.ext (Eq.trans ?_ hw.symm))
      refine Eq.trans ?_ (Bordism.edgeParam_const (L := op ⦋0⦌) v s)
      refine congrArg (fun t ↦ (Bordism.edgeParam t s : ℝ)) (SSet.stdSimplex.objEquiv.injective ?_)
      exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext hv))
    let γ := (toFactoring 1 j ≫ (factoring 1 j).ι)
    refine hc.symm.trans (SSet.π₀.sound (SSet.Edge.mk (γ.app (op ⦋1⦌) P) ?_ ?_)).symm
    · refine (SSet.δ_naturality_apply γ _ _).symm.trans ?_
      refine (congrArg (γ.app (op ⦋0⦌)) ((hend 1 0 (by decide) 0 (by simp)).trans
        (Subtype.ext (RectilinearFamily.fromId_zero (l := 0) f) : _ = (⟨RectilinearFamily.id n
          (SegalGamma.mk 1) 0, RectilinearFamily.isActive_id _⟩ : (BallDiscs.rectilinearSpace n
            (SegalGamma.mk 1) (SegalGamma.mk 1) IsActiveMap) _⦋0⦌)))).trans ?_
      rfl
    · refine (SSet.δ_naturality_apply γ _ _).symm.trans ?_
      refine (congrArg (γ.app (op ⦋0⦌)) ((hend 0 1 (by decide) 1 (by simp)).trans
        (Subtype.ext (RectilinearFamily.fromId_one hf) : _ =
            (⟨f, hf⟩ : (BallDiscs.rectilinearSpace n
          (SegalGamma.mk 1) (SegalGamma.mk 1) IsActiveMap) _⦋0⦌)))).trans ?_
      rfl
  exact nonempty_edge_of_π₀_mk_eq ((key g).trans (key g').symm)

namespace DiscsAndOpens

variable {S : SymmetricMonoidalQuasicategory.{u}} (H : NerveSection (toGamma M).toNerve S.diagram)
  (U : Opens M.carrier)

/-- The values of a section on the cone over the discs in an open subset. -/
noncomputable def coneValue :
    SSet.uliftFunctor.{u, 0}.obj (DiscCone.nerve (M.restrictOpen U)) ⟶ S.underlying where
  app m := ↾fun x ↦ pushedValue H ((ofCone M U).app m x.down)
  naturality m m' g := ConcreteCategory.hom_ext _ _ fun x ↦ by
    show pushedValue H ((ofCone M U).app m' ((DiscCone.nerve _).map g x.down)) = _
    rw [NatTrans.naturality_apply (ofCone M U) g x.down]
    exact pushedValue_map_of_isActiveSimplex H g (isActiveSimplex_ofCone (l := m.unop.len) x.down)

/-- The cone sends the edge of a map to the edge of that map. -/
theorem ofCone_coherentEdge {X Y : Option SegalGamma}
    (g : DiscConeHom (M.restrictOpen U) X Y 0) :
    (ofCone M U).app (op ⦋1⦌) (coherentEdge (C := DiscCone (M.restrictOpen U))
        (A := DiscCone.of X) (B := DiscCone.of Y) g) =
      coherentEdge (C := DiscsAndOpens M) (A := DiscsAndOpens.of (ofConeObj U X))
        (B := DiscsAndOpens.of (ofConeObj U Y)) (ofConeHom g) :=
  edge_ext rfl rfl (heq_of_eq ((congrArg ofConeHom (edgeMap_coherentEdge
    (C := DiscCone (M.restrictOpen U)) (A := DiscCone.of X) (B := DiscCone.of Y) g)).trans
      (edgeMap_coherentEdge (C := DiscsAndOpens M) (A := DiscsAndOpens.of (ofConeObj U X))
        (B := DiscsAndOpens.of (ofConeObj U Y)) (ofConeHom g)).symm))

/-- At one disc in one open subset the pushed value is the value of the section. -/
theorem coneValue_embedding (g : DiscConeHom (M.restrictOpen U) (some (SegalGamma.mk 1)) none 0)
    {a : DiscsAndOpensHom M (.inl (SegalGamma.mk 1)) (.inr (OpenTuple.one U)) 0}
    (hg : ofConeHom g = a) :
    (coneValue H U).app (op ⦋1⦌) ⟨coherentEdge (C := DiscCone (M.restrictOpen U))
        (A := DiscCone.of (some (SegalGamma.mk 1))) (B := DiscCone.of none) g⟩ =
      H.app (m := op ⦋1⦌) (coherentEdge (C := DiscsAndOpens M)
        (A := DiscsAndOpens.of (.inl (SegalGamma.mk 1)))
        (B := DiscsAndOpens.of (.inr (OpenTuple.one U))) a) := by
  subst hg
  refine (congrArg (pushedValue H) (ofCone_coherentEdge U g)).trans ?_
  have h : SegalGamma.sumMap 1 = 𝟙 (SegalGamma.mk 1) :=
    SegalGamma.hom_ext fun i ↦ congrArg some (Subsingleton.elim (α := Fin 1) 0 i)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    ((congrArg S.diagram.map h).trans (S.diagram.map_id _)) _) _

/-- Maps to the manifold joined by a path have equivalent values together. -/
theorem isEquivalenceEdge_coneValue_of_edge {X : Option SegalGamma}
    {a b : (DiscCone.homSpace (M.restrictOpen U) X none) _⦋0⦌} (e : SSet.Edge a b)
    (hb : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((coneValue H U).app (op ⦋1⦌)
      ⟨coherentEdge (C := DiscCone (M.restrictOpen U)) (A := DiscCone.of X)
        (B := DiscCone.of none) b⟩))) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((coneValue H U).app (op ⦋1⦌)
      ⟨coherentEdge (C := DiscCone (M.restrictOpen U)) (A := DiscCone.of X)
        (B := DiscCone.of none) a⟩)) := by
  have := S.isQuasicategory (SegalGamma.mk 1)
  let C := DiscCone (M.restrictOpen U)
  let N := SimplicialNerve (ForgetEnrichment SSet.{0} C)
  let G := coneValue H U
  let t : N.obj (op ⦋2⦌) := coherentNerve.compositeTriangle (C := C) (A := DiscCone.of X)
    (B := DiscCone.of X) (D := DiscCone.of none)
    ((eId SSet.{0} (DiscCone.of X : C)).app (op ⦋0⦌) PUnit.unit) b
    (e.ofEq rfl (coherentTriangle.eId_comp_apply (C := C) _).symm)
  have face : ∀ i, S.underlying.δ i (G.app _ ⟨t⟩) = G.app _ ⟨N.δ i t⟩ := fun i ↦
    (SSet.δ_naturality_apply G i _).symm
  refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_
    ((isEquivalenceEdge_triangle (G.app _ ⟨t⟩) ?_).1 ?_)
  · exact (face 1).trans (congrArg (fun z ↦ G.app _ ⟨z⟩)
      (coherentNerve.δ_one_compositeTriangle (C := C) _ _ _))
  · refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_ hb
    exact (congrArg (fun z ↦ G.app _ ⟨z⟩)
      (coherentNerve.δ_zero_compositeTriangle (C := C) _ _ _)).symm.trans (face 0).symm
  · refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_
      (SSet.isEquivalenceEdge_σ (G.app (op ⦋0⦌) ⟨N.δ 1
        (coherentEdge ((eId SSet.{0} (DiscCone.of X : C)).app (op ⦋0⦌) PUnit.unit))⟩))
    refine Eq.trans ?_ (face 2).symm
    refine (SSet.σ_naturality_apply G 0 _).symm.trans (congrArg (fun z ↦ G.app _ ⟨z⟩) ?_)
    exact (coherentNerve.σ_δ_one_coherentEdge _).trans
      (coherentNerve.δ_two_compositeTriangle (C := C) _ _ _).symm

/-- If an open subset is the image of a disc and its values over discs form a colimit, some map
of one disc into it has an equivalence as value. -/
theorem exists_isEquivalenceEdge_coneValue (j : FramedEmbeddingFamily (M.restrictOpen U) 1 0)
    (hj : Function.Surjective fun p : Fin 1 × Disc n ↦ j.toFun p.1 p.2 base)
    (hc : SSet.IsColimitCylinder (discsCylinder H U) (openValue H U)) :
    ∃ g : DiscConeHom (M.restrictOpen U) (some (SegalGamma.mk 1)) none 0,
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((coneValue H U).app (op ⦋1⦌)
        ⟨coherentEdge (C := DiscCone (M.restrictOpen U))
          (A := DiscCone.of (some (SegalGamma.mk 1))) (B := DiscCone.of none) g⟩)) := by
  have := S.isQuasicategory (SegalGamma.mk 1)
  obtain ⟨k, hk, hobj⟩ := DiscCone.exists_rightAnodyne_point j
  obtain ⟨Z, i, q, t, hi, ht, hiq, htq⟩ := SSet.exists_finalFactorisation_over
    (isRightFibration_discsOverForget (M.restrictOpen U)) (DiscCone.unionPart j).ι
    (DiscCone.isWeakEquivalence_baseChange_unionPart hj)
  let F := SSet.uliftFunctor.{u, 0}
  let p := k ≫ (DiscCone.unionPart j).ι
  have hki := SSet.rightAnodyne_uliftFunctor_map.{u}
    (SSet.rightAnodyne.comp_mem _ _ hk hi)
  have hFt := SSet.rightAnodyne_uliftFunctor_map.{u} ht
  have : Mono (F.map (k ≫ i)) := SSet.rightAnodyne_le_monomorphisms _ hki
  have : Mono (F.map t) := SSet.rightAnodyne_le_monomorphisms _ hFt
  have hkq : SSet.ι₁ ≫ F.map q ▷ Δ[1] ≫ discsCylinder H U = SSet.const (openValue H U) := by
    rw [SSet.ι₁_comp_assoc, ι₁_discsCylinder, SSet.comp_const]
  have hp : SSet.IsColimitCylinder (F.map p ▷ Δ[1] ≫ discsCylinder H U) (openValue H U) := by
    have e : F.map p = F.map (k ≫ i) ≫ F.map q := by
      rw [← F.map_comp, Category.assoc, hiq]
    rw [e, comp_whiskerRight_assoc, SSet.IsColimitCylinder.precomp_iff_rightAnodyne hkq _ hki,
      ← SSet.IsColimitCylinder.precomp_iff_rightAnodyne hkq _ hFt, ← comp_whiskerRight_assoc,
      ← F.map_comp, htq, F.map_id, id_whiskerRight, Category.id_comp]
    exact hc
  let o : (Δ[0] : SSet.{0}) _⦋0⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 _)
  let v : (discsOver (M.restrictOpen U)) _⦋0⦌ := SSet.yonedaEquiv p
  let w := (discsOver (M.restrictOpen U)).σ 0 v
  let σ : (DiscCone.nerve (M.restrictOpen U)).obj (op ⦋1⦌) :=
    (DiscCone.nerve (M.restrictOpen U)).map
      (raise (m := ⦋1⦌) (SSet.stdSimplex.asOrderHom (SSet.stdSimplex.objMk₁.{0} 1))).op w.1
  obtain ⟨g, hg⟩ := exists_coherentEdge_eq (C := DiscCone (M.restrictOpen U))
    (A := DiscCone.of (some (SegalGamma.mk 1))) (B := DiscCone.of none) σ
    (congrArg (fun o ↦ ForgetEnrichment.of SSet.{0} (DiscCone.of (M := M.restrictOpen U) o)) hobj)
    (congrArg (fun o ↦ ForgetEnrichment.of SSet.{0} (DiscCone.of (M := M.restrictOpen U) o)) v.2.1)
  refine ⟨g, SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_
    (hp.isEquivalenceEdge_leg_of_isTerminal (Limits.IsTerminal.ofIso
      SSet.stdSimplex.isTerminalObj₀ (SSet.stdSimplexUliftIso.{u} 0).symm) ⟨o⟩)⟩
  refine Eq.trans ?_ (congrArg (fun z ↦ (coneValue H U).app (op ⦋1⦌) ⟨z⟩) hg.symm)
  show pushedValue H (coneSimplex M U (p.app _ ((Δ[0] : SSet.{0}).σ 0 o)) _) =
    pushedValue H ((ofCone M U).app _ σ)
  rw [SSet.σ_naturality_apply]
  exact congrArg (pushedValue H) (NatTrans.naturality_apply (ofCone M U) _ w.1).symm

end DiscsAndOpens

open DiscsAndOpens in
/-- A chiral homology extension sends every disc in an open subset which is the image of a disc
to an equivalence. -/
theorem DiscAlgebra.IsChiralHomologyExtension.isEquivalenceEdge_disc
    {S : SymmetricMonoidalQuasicategory.{u}} {A : DiscAlgebra n S}
    {H : NerveSection (DiscsAndOpens.toGamma M).toNerve S.diagram}
    (hH : A.IsChiralHomologyExtension M H) {U : Opens M.carrier}
    (j : FramedEmbeddingFamily M 1 0)
    (hj : Set.range (fun x : Disc n ↦ j.toFun 0 x base) = (U : Set M.carrier))
    (d : DiscsInOpens M (SegalGamma.mk 1) (OpenTuple.one U) 0)
    (hd : d.map = 𝟙 (SegalGamma.mk 1)) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (H.app (m := op ⦋1⦌)
      (coherentEdge (C := DiscsAndOpens M) (A := DiscsAndOpens.of (.inl (SegalGamma.mk 1)))
        (B := DiscsAndOpens.of (.inr (OpenTuple.one U))) (DiscsAndOpensHom.embedding d)))) := by
  let dj : DiscsInOpens M (SegalGamma.mk 1) (OpenTuple.one U) 0 :=
    { map := 𝟙 _
      disc := fun _ _ ↦ j
      inside := fun _ _ _ _ x s ↦ by
        rw [Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) s base]
        exact hj.subset ⟨x, rfl⟩
      disjoint := fun a b _ _ h ↦ absurd (Subsingleton.elim (α := Fin 1) a b) h }
  let j' := FramedEmbeddingFamily.ofDiscsInOpens dj fun _ ↦ Option.some_ne_none _
  have hj' : Function.Surjective fun p : Fin 1 × Disc n ↦ j'.toFun p.1 p.2 base := by
    rintro ⟨_, y, hy, rfl⟩
    obtain ⟨x, hx⟩ := hj.symm.subset hy
    exact ⟨(0, x), Subtype.ext (congrArg Subtype.val hx :)⟩
  obtain ⟨g₀, h₀⟩ := exists_isEquivalenceEdge_coneValue H U j' hj'
    (isColimitCylinder_discsCylinder H hH.restrict (hH.isColimitCocone_openCocone U))
  obtain ⟨g, hg⟩ := exists_ofConeHom (U := U) (X := some (SegalGamma.mk 1)) (Y := none)
    (DiscsAndOpensHom.embedding d) fun i ↦ by
      show d.map.toFun i ≠ none
      rw [hd]
      exact Option.some_ne_none _
  let ι := (DiscCone.embeddingIso (M := M.restrictOpen U) (SegalGamma.mk 1))
  obtain ⟨e⟩ := FramedEmbeddingFamily.nonempty_edge_of_surjective hj'
    (ι.hom.app (op ⦋0⦌) g) (ι.hom.app (op ⦋0⦌) g₀)
  have hback : ∀ x, ι.inv.app (op ⦋0⦌) (ι.hom.app (op ⦋0⦌) x) = x := fun x ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app ι.hom_inv_id (op ⦋0⦌)) x
  have key := isEquivalenceEdge_coneValue_of_edge H U
    ((e.map ι.inv).ofEq (hback g) (hback g₀)) h₀
  refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_ key
  exact coneValue_embedding H U g hg

end Canon
