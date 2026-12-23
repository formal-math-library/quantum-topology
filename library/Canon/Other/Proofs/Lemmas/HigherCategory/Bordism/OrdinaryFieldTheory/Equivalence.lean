import Canon.Other.Proofs.HigherCategory.Bordism.OrdinaryFieldTheory
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OfDim.EndLifting
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.EmbeddingBlend
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.EndExchange
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.HomClasses
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.SlabBordism
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.VertexThickening

/-!
# When a functor out of bordisms of closed manifolds is an equivalence

A functor from `nCob` into the homotopy category of bordisms in one direction which takes each
manifold to its thickenings and the class of a bordism to that of its embeddings with product ends
is essentially surjective. It is full once classes between thickenings are those of elements with
thickened ends, up to classes of paths of thickenings, and faithful once two elements with
thickened ends and equal classes are straight slabs of equivalent bordisms. An element with
thickened ends is a straight slab and ends of elements can be moved along paths, so only one fact
on elements is left: those joined by a path with ends in products are slabs of equivalent bordisms.

## Main results

* `Canon.Bordism.essSurj_of_isThickening`, `Canon.Bordism.full_of_imageEdge`,
  `Canon.Bordism.faithful_of_imageEdge`.
* `Canon.Bordism.full_of_thickeningObjIso`, `Canon.Bordism.faithful_of_isEdgeIn`.
-/

open CategoryTheory Simplicial Opposite Set

noncomputable section

namespace Canon.Bordism

variable {d : ℕ}
  {hP : ((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)).IsSegalSpace}
  {G : UnorientedBord d ⥤ SimplicialSpace.HomotopyCategory
    ((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)) hP}

/-- Every closed manifold has a thickening among the objects of bordisms in one direction. -/
theorem exists_thickening (M : ClosedManifold d) :
    ∃ (x : (((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)) _⦋0⦌) _⦋0⦌)
      (a : M.carrier → ℕ → ℝ), IsThickening x M a := by
  obtain ⟨a, N, ha⟩ := exists_isSmoothEmbedding_nat M
  exact ⟨thickeningFamily (fun _ ↦
      { lo := fun _ _ ↦ 0
        hi := fun _ _ ↦ 1
        continuous_lo := fun _ ↦ continuous_const
        continuous_hi := fun _ ↦ continuous_const
        lo_lt_hi := fun _ _ ↦ zero_lt_one
        monotone_lo := fun _ ↦ monotone_const
        monotone_hi := fun _ ↦ monotone_const })
      (IsEmbeddingFamily.of_isSmoothEmbedding ⟨N, ha⟩), a,
    isThickening_thickeningFamily _ _ (stdSimplex.vertex 0) ⟨N, ha⟩⟩

/-- A functor taking each manifold to its thickenings is essentially surjective. -/
theorem essSurj_of_isThickening
    (φ : ∀ (M : UnorientedBord d)
      (v : (((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)) _⦋0⦌) _⦋0⦌)
      (a : M.manifold.carrier → ℕ → ℝ), IsThickening v M.manifold a → (G.obj M ≅ ⟨v⟩)) :
    G.EssSurj :=
  ⟨fun ⟨v⟩ ↦ by
    obtain ⟨w, M, a, ha, ⟨r⟩⟩ := exists_edge_isThickening v
    exact ⟨⟨M⟩, ⟨φ ⟨M⟩ w a ha ≪≫ SimplicialSpace.HomotopyCategory.isoOfEdge r⟩⟩⟩

variable (φ : ∀ (M : UnorientedBord d)
    (v : (((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)) _⦋0⦌) _⦋0⦌)
    (a : M.manifold.carrier → ℕ → ℝ), IsThickening v M.manifold a → (G.obj M ≅ ⟨v⟩))
  (hmap : ∀ (M N : UnorientedBord d) (W : UnorientedBordism M.manifold N.manifold)
    (v : (((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)) _⦋1⦌) _⦋0⦌)
    (a₀ : M.manifold.carrier → ℕ → ℝ) (a₁ : N.manifold.carrier → ℕ → ℝ)
    (t₀ : IsThickening ((SimplicialSpace.vertexMap _ ⦋1⦌ 0).app (op ⦋0⦌) v) M.manifold a₀)
    (t₁ : IsThickening ((SimplicialSpace.vertexMap _ ⦋1⦌ 1).app (op ⦋0⦌) v) N.manifold a₁),
    IsEmbeddedBordism v W a₀ a₁ →
      G.map (UnorientedBord.homMk W) ≫ (φ N _ a₁ t₁).hom =
        (φ M _ a₀ t₀).hom ≫ SimplicialSpace.HomotopyCategory.imageEdge hP (𝟙 _) v)
include hmap

/-- The functor is full when every class between thickenings is conjugate, by classes of paths
along which the comparisons agree, to that of an element with an embedded bordism. -/
theorem full_of_imageEdge
    (hclass : ∀ (M N : UnorientedBord d)
      (x y : (((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)) _⦋0⦌) _⦋0⦌)
      (a : M.manifold.carrier → ℕ → ℝ) (b : N.manifold.carrier → ℕ → ℝ)
      (tx : IsThickening x M.manifold a) (ty : IsThickening y N.manifold b)
      (g : (⟨x⟩ : SimplicialSpace.HomotopyCategory _ hP) ⟶ ⟨y⟩),
      ∃ (W : UnorientedBordism M.manifold N.manifold)
        (σ : (((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)) _⦋1⦌) _⦋0⦌)
        (t₀ : IsThickening ((SimplicialSpace.vertexMap _ ⦋1⦌ 0).app (op ⦋0⦌) σ) M.manifold a)
        (t₁ : IsThickening ((SimplicialSpace.vertexMap _ ⦋1⦌ 1).app (op ⦋0⦌) σ) N.manifold b)
        (u : (⟨x⟩ : SimplicialSpace.HomotopyCategory _ hP) ⟶
          ⟨(SimplicialSpace.vertexMap _ ⦋1⦌ 0).app (op ⦋0⦌) σ⟩)
        (u' : (⟨y⟩ : SimplicialSpace.HomotopyCategory _ hP) ⟶
          ⟨(SimplicialSpace.vertexMap _ ⦋1⦌ 1).app (op ⦋0⦌) σ⟩),
        IsEmbeddedBordism σ W a b ∧ (φ M x a tx).hom ≫ u = (φ M _ a t₀).hom ∧
          (φ N y b ty).hom ≫ u' = (φ N _ b t₁).hom ∧
          g ≫ u' = u ≫ SimplicialSpace.HomotopyCategory.imageEdge hP (𝟙 _) σ) :
    G.Full :=
  ⟨fun {M N} g ↦ by
    obtain ⟨x, a, tx⟩ := exists_thickening M.manifold
    obtain ⟨y, b, ty⟩ := exists_thickening N.manifold
    obtain ⟨W, σ, t₀, t₁, u, u', hW, hu, hu', hg⟩ :=
      hclass M N x y a b tx ty ((φ M x a tx).inv ≫ g ≫ (φ N y b ty).hom)
    refine ⟨UnorientedBord.homMk W, (cancel_mono (φ N _ b t₁).hom).1 ?_⟩
    refine (hmap M N W σ a b t₀ t₁ hW).trans
      ((congrArg (fun z ↦ CategoryStruct.comp z _) hu.symm).trans ((Category.assoc _ _ _).trans
        ((congrArg (CategoryStruct.comp _) hg.symm).trans ?_)))
    simp only [Category.assoc, hu']
    exact Iso.hom_inv_id_assoc _ _⟩

/-- The functor is faithful when elements with the same thickened ends and equal classes are
slabs of equivalent bordisms. -/
theorem faithful_of_imageEdge
    (hslab : ∀ (M N : ClosedManifold d) (W W' : UnorientedBordism M N)
      (v v' : (((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)) _⦋1⦌) _⦋0⦌)
      (a : M.carrier → ℕ → ℝ) (b : N.carrier → ℕ → ℝ),
      IsThickening ((SimplicialSpace.vertexMap _ ⦋1⦌ 0).app (op ⦋0⦌) v) M a →
      IsThickening ((SimplicialSpace.vertexMap _ ⦋1⦌ 1).app (op ⦋0⦌) v) N b →
      IsStraightSlab v W a b → IsStraightSlab v' W' a b →
      ∀ (h₀ : (SimplicialSpace.vertexMap _ ⦋1⦌ 0).app (op ⦋0⦌) v =
          (SimplicialSpace.vertexMap _ ⦋1⦌ 0).app (op ⦋0⦌) v')
        (h₁ : (SimplicialSpace.vertexMap _ ⦋1⦌ 1).app (op ⦋0⦌) v =
          (SimplicialSpace.vertexMap _ ⦋1⦌ 1).app (op ⦋0⦌) v'),
      SimplicialSpace.HomotopyCategory.imageEdge hP (𝟙 _) v ≫
          eqToHom (congrArg SimplicialSpace.HomotopyCategory.mk h₁) =
        eqToHom (congrArg SimplicialSpace.HomotopyCategory.mk h₀) ≫
          SimplicialSpace.HomotopyCategory.imageEdge hP (𝟙 _) v' →
      W.IsEquivalent W') :
    G.Faithful :=
  ⟨fun {M N f f'} h ↦ by
    obtain ⟨W, rfl⟩ := UnorientedBord.homMk_surjective f
    obtain ⟨W', rfl⟩ := UnorientedBord.homMk_surjective f'
    obtain ⟨a, R, ha⟩ := exists_isSmoothEmbedding_nat M.manifold
    obtain ⟨b, R', hb⟩ := exists_isSmoothEmbedding_nat N.manifold
    obtain ⟨η, hη, hW⟩ := exists_isStraightSlab W ⟨R, ha⟩ ⟨R', hb⟩ zero_lt_one
    obtain ⟨η', hη', hW'⟩ := exists_isStraightSlab W' ⟨R, ha⟩ ⟨R', hb⟩ zero_lt_one
    have hu : 0 < min (min η η') 8⁻¹ := lt_min (lt_min hη hη') (by norm_num)
    have hgap : (0 : ℝ) + 2 * min (min η η') 8⁻¹ ≤ 1 - 2 * min (min η η') 8⁻¹ := by
      linarith [min_le_right (min η η') (8⁻¹ : ℝ)]
    let P := (PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)
    have slab : ∀ {V : UnorientedBordism M.manifold N.manifold} {ε : ℝ},
        (∀ (u : ℝ) (hu : 0 < u), u ≤ ε → ∀ hgap : (0 : ℝ) + 2 * u ≤ 1 - 2 * u,
          ∀ (k : Fin 1 → ℕ), k 0 ≠ 0 →
          ∃ v : BordismFamilyOfDim (d + 1) 1 1 k (SimplexCategory.mk 0).len,
            IsStraightSlab v V a b ∧ v.intervals = thirdsGrid hgap hu k 0 ∧
            (∀ {k' : Fin 1 → ℕ} (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : ⦋0⦌ ⟶ ⦋0⦌),
              (g 0 (Fin.last (k' 0)) : ℕ) = 0 →
                IsThickening (v.reindex some g f) M.manifold a) ∧
            ∀ {k' : Fin 1 → ℕ} (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : ⦋0⦌ ⟶ ⦋0⦌),
              (g 0 0 : ℕ) ≠ 0 → IsThickening (v.reindex some g f) N.manifold b) →
        min (min η η') 8⁻¹ ≤ ε →
        ∃ v : (P _⦋1⦌) _⦋0⦌, IsStraightSlab v V a b ∧
          BordismFamilyOfDim.intervals v = thirdsGrid hgap hu _ 0 ∧
          IsThickening ((P.vertexMap ⦋1⦌ 0).app (op ⦋0⦌) v) M.manifold a ∧
          IsThickening ((P.vertexMap ⦋1⦌ 1).app (op ⦋0⦌) v) N.manifold b :=
      fun {V ε} hV hε ↦ by
        refine Exists.imp (fun v hv ↦ ⟨hv.1, hv.2.1, hv.2.2.1 _ _ rfl, hv.2.2.2 _ _ ?_⟩)
          (hV _ hu hε hgap _ ?_) <;> exact one_ne_zero
    obtain ⟨v, hv, hI, t₀, t₁⟩ := slab hW ((min_le_left _ _).trans (min_le_left _ _))
    obtain ⟨v', hv', hI', t₀', t₁'⟩ := slab hW' ((min_le_left _ _).trans (min_le_right _ _))
    refine UnorientedBord.homMk_sound ?_
    have hJ : ∀ i : Fin 2, BordismFamilyOfDim.intervals ((P.vertexMap ⦋1⦌ i).app (op ⦋0⦌) v) =
        BordismFamilyOfDim.intervals ((P.vertexMap ⦋1⦌ i).app (op ⦋0⦌) v') := fun i ↦
      by
      show IntervalGrid.reindex (BordismFamilyOfDim.intervals v) _ _ =
        IntervalGrid.reindex (BordismFamilyOfDim.intervals v') _ _
      rw [hI.trans hI'.symm]
    have e₀ : (P.vertexMap ⦋1⦌ 0).app (op ⦋0⦌) v = (P.vertexMap ⦋1⦌ 0).app (op ⦋0⦌) v' :=
      BordismFamilyOfDim.ext (hJ 0) (funext fun β ↦ by
        obtain rfl : β = 0 := Subsingleton.elim β 0
        rw [t₀.2, t₀'.2, hJ 0])
    have e₁ : (P.vertexMap ⦋1⦌ 1).app (op ⦋0⦌) v = (P.vertexMap ⦋1⦌ 1).app (op ⦋0⦌) v' :=
      BordismFamilyOfDim.ext (hJ 1) (funext fun β ↦ by
        obtain rfl : β = 0 := Subsingleton.elim β 0
        rw [t₁.2, t₁'.2, hJ 1])
    refine hslab _ _ W W' v v' a b t₀ t₁ hv hv' e₀ e₁ ?_
    have hφ : ∀ {X : UnorientedBord d} {x x' : (P _⦋0⦌) _⦋0⦌} {c : X.manifold.carrier → ℕ → ℝ}
        (e : x = x') (t : IsThickening x X.manifold c) (t' : IsThickening x' X.manifold c),
        (φ X x c t).hom ≫ eqToHom (congrArg SimplicialSpace.HomotopyCategory.mk e) =
          (φ X x' c t').hom := by
      intro X x x' c e t t'
      subst e
      exact Category.comp_id _
    exact (cancel_epi (φ M _ a t₀).hom).1 <|
      ((Category.assoc _ _ _).symm.trans ((congrArg (fun z ↦ CategoryStruct.comp z _)
        (hmap M N W v a b t₀ t₁ hv.isEmbeddedBordism).symm).trans ((Category.assoc _ _ _).trans
          (congrArg (CategoryStruct.comp _) (hφ e₁ t₁ t₁'))))).trans <|
      ((congrArg (fun z ↦ CategoryStruct.comp z _) h).trans
        (hmap M N W' v' a b t₀' t₁' hv'.isEmbeddedBordism)).trans <|
      ((congrArg (fun z ↦ CategoryStruct.comp z _) (hφ e₀ t₀ t₀').symm).trans
        (Category.assoc _ _ _))⟩

section Ends

open SimplicialSpace (IsEdgeIn)

omit hmap in
/-- Moving the last end of an edge preserves the thickenings by any two embeddings. -/
theorem preserves_endThickenings {M N : ClosedManifold d} (a : M.carrier → ℕ → ℝ)
    (b : N.carrier → ℕ → ℝ) : (lastEndLifting d).Preserves (endThickenings a b) :=
  preserves_lastEndLifting d (fun _ ↦ range a) fun _ ↦ range b

variable [∀ c, SSet.KanComplex (((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)).obj c)]

/-- The functor is full when the comparisons commute with the canonical isomorphisms of
thickenings. -/
theorem full_of_thickeningObjIso
    (hφ : ∀ (M : UnorientedBord d) x y (a : M.manifold.carrier → ℕ → ℝ)
      (tx : IsThickening x M.manifold a) (ty : IsThickening y M.manifold a),
      (φ M x a tx).hom ≫ (thickeningObjIso (hX := hP) tx ty).hom = (φ M y a ty).hom) :
    G.Full := by
  refine full_of_imageEdge φ hmap fun M N x y a b tx ty g ↦ ?_
  obtain ⟨σ, t₀, t₁, hg⟩ := exists_edgeClass_thickening (preserves_endThickenings a b)
    (preserves_exchangeEnds (preserves_endThickenings b a)) tx ty g
  obtain ⟨W, hW⟩ := exists_isEmbeddedBordism_of_vertexMap t₀ t₁
  exact ⟨W, σ, t₀, t₁, _, _, hW, hφ M x _ a tx t₀, hφ N y _ b ty t₁, hg⟩

/-- The functor is faithful when two elements joined by a path with ends in the products are
straight slabs of equivalent bordisms. -/
theorem faithful_of_isEdgeIn
    (hedge : ∀ (M N : ClosedManifold d) (W W' : UnorientedBordism M N)
      (σ τ : (((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)) _⦋1⦌) _⦋0⦌)
      (a : M.carrier → ℕ → ℝ) (b : N.carrier → ℕ → ℝ),
      IsEdgeIn (endThickenings a b) σ τ →
      IsStraightSlab σ W a b → IsStraightSlab τ W' a b → W.IsEquivalent W') :
    G.Faithful := by
  refine faithful_of_imageEdge φ hmap fun M N W W' v v' a b ta tb hv hv' h₀ h₁ hcls ↦ ?_
  let P := (PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)
  let S := endThickenings a b
  have hvmem : ∀ k, (P.vertexMap ⦋1⦌ k).app (op ⦋0⦌) v ∈ (S k).obj _ :=
    Fin.forall_fin_two.2 ⟨ta.mem_productSubcomplex, tb.mem_productSubcomplex⟩
  have hiso : ∀ {Z : ClosedManifold d} {x y : (P _⦋0⦌) _⦋0⦌} {e : Z.carrier → ℕ → ℝ}
      (tx : IsThickening x Z e) (ty : IsThickening y Z e) (h : x = y),
      (thickeningObjIso (hX := hP) tx ty).hom =
        eqToHom (congrArg SimplicialSpace.HomotopyCategory.mk h) := by
    intro Z x y e tx ty h
    subst h
    exact congrArg Iso.hom (thickeningObjIso_refl tx)
  have ta' : IsThickening ((P.vertexMap ⦋1⦌ 0).app (op ⦋0⦌) v') M a := h₀ ▸ ta
  have tb' : IsThickening ((P.vertexMap ⦋1⦌ 1).app (op ⦋0⦌) v') N b := h₁ ▸ tb
  have hchain := eqvGen_isEdgeIn_of_thickeningObjIso_comm (preserves_endThickenings a b)
    (preserves_exchangeEnds (preserves_endThickenings b a))
    ta tb ta' tb' ((congrArg (CategoryStruct.comp _) (hiso tb tb' h₁)).trans
      (hcls.trans (congrArg (fun z ↦ CategoryStruct.comp z _) (hiso ta ta' h₀).symm)))
  -- along the chain the ends stay in the products and the slabs stay equivalent
  have key : ∀ {σ τ}, Relation.EqvGen (IsEdgeIn S) σ τ →
      ((∀ k, (P.vertexMap ⦋1⦌ k).app (op ⦋0⦌) σ ∈ (S k).obj _) ↔
        ∀ k, (P.vertexMap ⦋1⦌ k).app (op ⦋0⦌) τ ∈ (S k).obj _) ∧
      ((∀ k, (P.vertexMap ⦋1⦌ k).app (op ⦋0⦌) σ ∈ (S k).obj _) →
        ∀ V V', IsStraightSlab σ V a b → IsStraightSlab τ V' a b →
          UnorientedBordism.IsEquivalent V V') := by
    intro σ τ h
    induction h with
    | rel σ τ h =>
      obtain ⟨r, hr⟩ := id h
      have hends : ∀ k, (P.vertexMap ⦋1⦌ k).app (op ⦋0⦌) σ ∈ (S k).obj _ ∧
          (P.vertexMap ⦋1⦌ k).app (op ⦋0⦌) τ ∈ (S k).obj _ :=
        fun k ↦ (PathGroupoid.pathsIn_cls (hr k)).mem
      exact ⟨iff_of_true (fun k ↦ (hends k).1) fun k ↦ (hends k).2,
        fun _ V V' ↦ hedge M N V V' σ τ a b h⟩
    | refl σ =>
      refine ⟨Iff.rfl, fun h V V' ↦ hedge M N V V' σ σ a b ⟨SSet.Edge.id σ, fun k ↦ ?_⟩⟩
      show (P.vertexMap ⦋1⦌ k).app _ ((P _⦋1⦌).σ 0 σ) ∈ _
      rw [show (P.vertexMap ⦋1⦌ k).app _ ((P _⦋1⦌).σ 0 σ) = (P _⦋0⦌).σ 0 _ from
        NatTrans.naturality_apply (P.vertexMap ⦋1⦌ k) (SimplexCategory.σ 0).op σ]
      exact (S k).map (SimplexCategory.σ 0).op (h k)
    | symm σ τ _ ih =>
      exact ⟨ih.1.symm, fun h V V' hV hV' ↦ (ih.2 (ih.1.2 h) V' V hV' hV).symm⟩
    | trans σ ρ τ _ _ ih ih' =>
      refine ⟨ih.1.trans ih'.1, fun h V V' hV hV' ↦ ?_⟩
      have hρ := ih.1.1 h
      obtain ⟨U, hU⟩ := exists_isStraightSlab_of_isThickening (d := d) (k := stepIndex ⦋1⦌)
        (k' := stepIndex ⦋0⦌) (k'' := stepIndex ⦋0⦌) (v := ρ)
        (g := stepMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
        (g' := stepMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))
        (isThickening_of_mem_productSubcomplex ta.1 (hρ 0)) rfl
        (isThickening_of_mem_productSubcomplex tb.1 (hρ 1)) rfl
      exact (ih.2 h V U hV hU).trans (ih'.2 hρ U V' hU hV')
  exact (key hchain).2 hvmem W W' hv hv'

end Ends

end Canon.Bordism
