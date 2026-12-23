import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.OpenCocone
import Canon.Other.Proofs.HigherCategory.Quasicategory.OverVertex

/-!
# The discs over an open subset as a slice

Among little discs and open subsets of a framed manifold the category of discs over an open subset
is the part of the slice over that open subset made of discs and of maps forgetting no disc, and
the cone over it is the tautological cocone of the slice.

## Main definitions

* `Canon.DiscsAndOpens.openVertex`: an open subset as a vertex.
* `Canon.DiscsAndOpens.discsToSlice`: the comparison with the slice over it.
* `Canon.DiscsAndOpens.activeDiscs`: its image.

## Main results

* `Canon.DiscsAndOpens.range_discsToSlice`
* `Canon.DiscsAndOpens.coneSimplex_eq_toConst`

See more: Lurie, *Higher algebra*, Section 3.1.2.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial

namespace Canon

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : FramedSubmanifold n E} {U : TopologicalSpace.Opens M.carrier}

namespace CoherentProjection

variable {C : Type} [EnrichedCategory SSet.{0} C] {D : Type} [Category.{0} D]
  (P : CoherentProjection C D) {m : SimplexCategoryᵒᵖ}
  (σ : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj m)

/-- Every simplex of maps between two vertices lies over the arrow of the chain. -/
theorem map_app_eq_toNerve_map {i j : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1)))}
    (h : i.as.down ⟶ j.as.down) {L : SimplexCategoryᵒᵖ}
    (p : (CategoryTheory.nerve (i ⟶ j)).obj L) :
    P.map ((σ.map i j).app L p) = (P.toNerve.app m σ).map h := by
  let q : i ⟶ j := (p : ComposableArrows (i ⟶ j) L.unop.len).obj 0
  have e : P.map ((σ.map i j).app L p) = P.ofPath σ q := by
    refine ((P.map_restrict (SimplexCategory.const ⦋0⦌ L.unop 0).op _).symm.trans ?_)
    refine (congrArg P.map (NatTrans.naturality_apply (σ.map i j)
      (SimplexCategory.const ⦋0⦌ L.unop 0).op p).symm).trans ?_
    exact congrArg (fun c ↦ P.map ((σ.map i j).app (op ⦋0⦌) c)) (ComposableArrows.ext₀ rfl)
  refine e.trans (P.ofPath_eq_of_hom σ ⟨⟨⟨?_⟩⟩⟩).symm
  rintro t (rfl | rfl)
  · exact q.left
  · exact q.right

end CoherentProjection

namespace FramedEmbeddingFamily

/-- Discs in one open subset, none forgotten, as a family of framed embeddings into it. -/
noncomputable def ofDiscsInOpens {X : SegalGamma} {l : ℕ}
    (d : DiscsInOpens M X (OpenTuple.one U) l) (hd : ∀ i, d.map.toFun i ≠ none) :
    FramedEmbeddingFamily (M.restrictOpen U) X.card l where
  toFun i x s := ⟨((d.disc i (hd i)).toFun 0 x s).1,
    ⟨_, d.inside i (hd i) (0 : Fin 1) (by
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hd i)
      rw [hj]
      exact congrArg some (Subsingleton.elim (α := Fin 1) _ _)) x s, rfl⟩⟩
  homotopy :=
    ⟨fun q ↦ (d.disc q.1.1.1 (hd _)).homotopy ((((0 : Fin 1), q.1.1.2), q.1.2), q.2), by
      have h : Continuous fun r : Fin X.card × ((Disc n × TopologicalSimplex l) × unitInterval) ↦
          (d.disc r.1 (hd _)).homotopy ((((0 : Fin 1), r.2.1.1), r.2.1.2), r.2.2) :=
        continuous_prod_of_discrete_left.2 fun i ↦ by
          exact (d.disc i (hd i)).homotopy.continuous.comp (by fun_prop)
      exact h.comp ((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk
        (((continuous_snd.comp (continuous_fst.comp continuous_fst)).prodMk
          (continuous_snd.comp continuous_fst)).prodMk continuous_snd))⟩
  smooth i := (d.disc i (hd i)).smooth 0
  injective s := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    have h' : (d.disc i (hd i)).toFun 0 x s = (d.disc j (hd j)).toFun 0 y s :=
      Subtype.ext (congrArg Subtype.val h :)
    by_cases hij : i = j
    · subst hij
      exact Prod.ext rfl
        (congrArg Prod.snd ((d.disc i (hd i)).injective s (a₁ := (0, x)) (a₂ := (0, y)) h') :)
    · refine absurd h' (d.disjoint i j _ _ hij ?_ x y s)
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 (hd i)
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (hd j)
      rw [ha, hb]
      exact congrArg some (Subsingleton.elim (α := Fin 1) _ _)
  det_ne_zero q := (d.disc q.1.1.1 (hd _)).det_ne_zero _
  homotopy_zero p := (d.disc p.1.1 (hd _)).homotopy_zero _
  homotopy_one i x s a := (d.disc i (hd i)).homotopy_one 0 x s a

end FramedEmbeddingFamily

namespace DiscsAndOpens

/-- Including framed embeddings into an open subset among discs in opens is injective. -/
theorem ofEmbedding_injective {X : SegalGamma} {l : ℕ} :
    Function.Injective (DiscsInOpens.ofEmbedding :
      FramedEmbeddingFamily (M.restrictOpen U) X.card l → _) := fun j j' h ↦ by
  have hd : ∀ i, j.includeOne i = j'.includeOne i := fun i ↦ by
    have key : ∀ d d' : DiscsInOpens M X (OpenTuple.one U) l, d = d' →
        ∀ h₁ h₂, d.disc i h₁ = d'.disc i h₂ := by
      rintro d _ rfl h₁ h₂
      rfl
    exact key _ _ h (Option.some_ne_none _) (Option.some_ne_none _)
  refine FramedEmbeddingFamily.ext (funext fun i ↦ funext fun x ↦ funext fun s ↦ ?_)
    (ContinuousMap.ext fun q ↦ ?_)
  · exact Subtype.ext (congrArg (fun f : FramedEmbeddingFamily M 1 l ↦ (f.toFun 0 x s).1) (hd i) :)
  · exact congrArg (fun f : FramedEmbeddingFamily M 1 l ↦
      f.homotopy ((((0 : Fin 1), q.1.1.2), q.1.2), q.2)) (hd q.1.1.1)

/-- Maps of the cone over the discs in an open subset are maps of discs and opens. -/
theorem ofConeHom_injective {X Y : Option SegalGamma} {l : ℕ} :
    Function.Injective (ofConeHom :
      DiscConeHom (M.restrictOpen U) X Y l → DiscsAndOpensHom M _ _ l) := fun f g h ↦ by
  cases f with
  | discs f hf => cases g with | discs g hg => cases h; rfl
  | embedding j => cases g with
    | embedding j' =>
      exact congrArg _ (ofEmbedding_injective (DiscsAndOpensHom.embedding.inj h))
  | apex => cases g; rfl

/-- A map between discs and an open subset which forgets no point is one of the cone. -/
theorem exists_ofConeHom {X Y : Option SegalGamma} {l : ℕ}
    (f : DiscsAndOpensHom M (ofConeObj U X) (ofConeObj U Y) l)
    (hf : ∀ i, (indexMap f).toFun i ≠ none) :
    ∃ g : DiscConeHom (M.restrictOpen U) X Y l, ofConeHom g = f := by
  rcases X with - | X <;> rcases Y with - | Y
  · cases f with
    | opens φ =>
      refine ⟨.apex, congrArg DiscsAndOpensHom.opens (Subtype.ext ?_)⟩
      refine SegalGamma.hom_ext fun i ↦ ?_
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hf i)
      exact Eq.trans (congrArg some (Subsingleton.elim (α := Fin 1) i j)) hj.symm
  · cases f
  · cases f with
    | embedding d =>
      refine ⟨.embedding (FramedEmbeddingFamily.ofDiscsInOpens d hf),
        congrArg DiscsAndOpensHom.embedding (DiscsInOpens.ext ?_ fun i h₁ h₂ ↦ ?_)⟩
      · refine SegalGamma.hom_ext fun i ↦ ?_
        obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hf i)
        exact Eq.trans (congrArg some (Subsingleton.elim (α := Fin 1) 0 j)) hj.symm
      · refine FramedEmbeddingFamily.ext (funext fun a ↦ funext fun x ↦ funext fun s ↦ ?_)
          (ContinuousMap.ext fun q ↦ ?_)
        · obtain rfl : a = 0 := Subsingleton.elim _ _
          rfl
        · obtain ⟨⟨⟨a, x⟩, s⟩, t⟩ := q
          obtain rfl : a = 0 := Subsingleton.elim _ _
          rfl
  · cases f with
    | discs f => exact ⟨.discs f hf, rfl⟩

variable (M U)

/-- An open subset alone as a vertex among discs and opens. -/
noncomputable abbrev openVertex : (nerve M) _⦋0⦌ :=
  (ofOpens M).ofNerve.app (op ⦋0⦌) (ComposableArrows.mk₀ (OpenTuple.one U))

variable {M U}

/-- The cone ends at the open subset. -/
theorem ofCone_last {m : SimplexCategoryᵒᵖ} (σ : (discsOver (M.restrictOpen U)).obj m) :
    (nerve M).map (SimplexCategory.const ⦋0⦌ ⦋m.unop.len + 1⦌ (Fin.last _)).op
      ((ofCone M U).app _ σ.1) = openVertex M U :=
  coherentNerve.vertex_ext (congrArg (fun o ↦ ForgetEnrichment.of SSet.{0}
    (DiscsAndOpens.of (ofConeObj U o) : DiscsAndOpens M)) σ.2.1)

variable (M U)

/-- The discs over an open subset in the slice over it. -/
noncomputable def discsToSlice :
    discsOver (M.restrictOpen U) ⟶ SSet.overVertex (openVertex M U) where
  app _ := ↾fun σ ↦ ⟨(ofCone M U).app _ σ.1, ofCone_last σ⟩
  naturality m m' g := ConcreteCategory.hom_ext _ _ fun σ ↦ Subtype.ext (by
    refine (NatTrans.naturality_apply (ofCone M U) (DiscCone.extendLast g.unop).op σ.1).trans
      (congrArg (fun k ↦ (nerve M).map k _) (congrArg Quiver.Hom.op ?_))
    ext i : 3
    induction i using Fin.lastCases with
    | last => exact (DiscCone.extendLast_last _).trans (SSet.overVertex.extendLast_last _).symm
    | cast i =>
      exact (DiscCone.extendLast_castSucc _ i).trans
        (SSet.overVertex.extendLast_castSucc _ i).symm)

/-- The simplices of the slice over an open subset made of discs and of maps forgetting none. -/
def activeDiscs : (SSet.overVertex (openVertex M U)).Subcomplex where
  obj m := {σ |
    (∀ i : Fin (m.unop.len + 1),
      ((ForgetEnrichment.to SSet.{0} (σ.1.obj ⟨⟨i.castSucc⟩⟩)).obj).isLeft) ∧
    ∀ {i j : Fin (m.unop.len + 1 + 1)} (h : i ⟶ j) (a : Fin _),
      ((NerveSection.chain (toGamma M).toNerve (m := op ⦋m.unop.len + 1⦌) σ.1).map h).toFun a ≠
        none}
  map {m m'} g σ hσ := by
    refine ⟨fun i ↦ ?_, fun {i j} h a ↦ ?_⟩
    · show ((ForgetEnrichment.to SSet.{0} (σ.1.obj
        ⟨⟨(SSet.overVertex.extendLast g.unop).toOrderHom i.castSucc⟩⟩)).obj).isLeft = true
      rw [SSet.overVertex.extendLast_castSucc]
      exact hσ.1 _
    · have e := NatTrans.naturality_apply (toGamma M).toNerve
        (SSet.overVertex.extendLast g.unop).op σ.1
      revert a h
      have key : ∀ c : ComposableArrows SegalGamma (m'.unop.len + 1),
          c = (CategoryTheory.nerve SegalGamma).map (SSet.overVertex.extendLast g.unop).op
            (NerveSection.chain (toGamma M).toNerve (m := op ⦋m.unop.len + 1⦌) σ.1) →
          ∀ (h : i ⟶ j) a, (c.map h).toFun a ≠ none := by
        rintro _ rfl h a
        exact hσ.2 (homOfLE ((SSet.overVertex.extendLast g.unop).toOrderHom.monotone h.le)) a
      exact key _ e

variable {M U}

/-- The cone over the discs is the tautological cocone of the slice. -/
theorem coneSimplex_eq_toConst {m : SimplexCategoryᵒᵖ}
    (σ : (discsOver (M.restrictOpen U)).obj m) (t : (Δ[1] : SSet.{0}).obj m) :
    coneSimplex M U σ t =
      (SSet.overVertex.toConst (openVertex M U)).h.app m ((discsToSlice M U).app m σ, t) :=
  rfl

instance : Mono (discsToSlice M U) := by
  refine (NatTrans.mono_iff_mono_app _).2 fun m ↦ (mono_iff_injective _).2 fun σ τ h ↦ ?_
  obtain ⟨⟨o, f, _, _⟩, hσ⟩ := σ
  obtain ⟨⟨o', f', _, _⟩, hτ⟩ := τ
  have h₀ : (ofCone M U).app _ _ = (ofCone M U).app _ _ := congrArg Subtype.val h
  obtain rfl : o = o' := funext fun x ↦ by
    have e := congrArg (fun s : (nerve M).obj (op ⦋m.unop.len + 1⦌) ↦
      (ForgetEnrichment.to SSet.{0} (s.obj x)).obj) h₀
    have key : ∀ {a b : Option SegalGamma}, ofConeObj (M := M) U a = ofConeObj U b → a = b := by
      rintro (- | a) (- | b) hab
      · rfl
      · cases hab
      · cases hab
      · exact congrArg some (Sum.inl.inj hab)
    exact congrArg (fun a ↦ ForgetEnrichment.of SSet.{0} (DiscCone.of (M := M.restrictOpen U) a))
      (key e)
  refine Subtype.ext (EnrichedFunctor.ext _ (fun _ ↦ rfl) fun x y ↦ ?_)
  refine (Category.comp_id _).trans
    (NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_))
  apply ofConeHom_injective (M := M) (U := U)
  have key : ∀ s s' : (nerve M).obj (op ⦋m.unop.len + 1⦌), s = s' →
      HEq ((s.map x y).app L p) ((s'.map x y).app L p) := by
    rintro s _ rfl
    exact HEq.rfl
  exact eq_of_heq (key _ _ h₀)

/-- The discs over an open subset are the active discs of the slice over it. -/
theorem range_discsToSlice :
    SSet.Subcomplex.range (discsToSlice M U) = activeDiscs M U := by
  refine le_antisymm ?_ ?_
  · rintro m _ ⟨σ, rfl⟩
    refine And.intro (fun i ↦ ?_) fun {i j} h a ↦ indexMap_ofConeHom_ne_none _ a
    have := σ.2.2 i
    show (ofConeObj U (DiscCone.vertexObj σ.1 i.castSucc)).isLeft = true
    generalize DiscCone.vertexObj σ.1 i.castSucc = o at this
    cases o with
    | none => exact absurd this Bool.false_ne_true
    | some X => rfl
  · rintro m ⟨⟨o, f, hid, hcomp⟩, hlast⟩ hτ
    have hobj := And.left hτ
    have hmap := @And.right _ _ hτ
    have hv : ∀ x, ∃ a : Option SegalGamma,
        o x = ForgetEnrichment.of SSet.{0} (DiscsAndOpens.of (ofConeObj U a) : DiscsAndOpens M) ∧
          ((x.as.down = Fin.last _ ∧ a = none) ∨ (x.as.down ≠ Fin.last _ ∧ a.isSome)) := by
      rintro ⟨⟨i⟩⟩
      induction i using Fin.lastCases with
      | last => exact ⟨none, congrArg (fun s : (nerve M) _⦋0⦌ ↦ s.obj ⟨⟨0⟩⟩) hlast,
          Or.inl ⟨rfl, rfl⟩⟩
      | cast i =>
        obtain ⟨X, hX⟩ := Sum.isLeft_iff.1 (hobj i)
        exact ⟨some X, congrArg (fun z ↦ ForgetEnrichment.of SSet.{0}
          (DiscsAndOpens.of z : DiscsAndOpens M)) hX,
          Or.inr ⟨(Fin.castSucc_lt_last i).ne, rfl⟩⟩
    choose a ha ha' using hv
    obtain rfl : o = fun x ↦
        ForgetEnrichment.of SSet.{0} (DiscsAndOpens.of (ofConeObj U (a x)) : DiscsAndOpens M) :=
      funext ha
    have hg : ∀ (x y : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1 + 1)))) L
        (p : (CategoryTheory.nerve (x ⟶ y)).obj L),
        ∃ g : DiscConeHom (M.restrictOpen U) (a x) (a y) L.unop.len,
          ofConeHom g = (f x y).app L p := fun x y L p ↦
      exists_ofConeHom _ fun i h ↦
        hmap (homOfLE (CoherentInclusion.down_le ((p : ComposableArrows _ L.unop.len).obj 0))) i
          ((congrArg (fun φ ↦ φ.toFun i) ((toGamma M).map_app_eq_toNerve_map
            (m := op ⦋m.unop.len + 1⦌) ⟨_, f, hid, hcomp⟩
            (homOfLE (CoherentInclusion.down_le ((p : ComposableArrows _ L.unop.len).obj 0)))
              p)).symm.trans h)
    choose g hg using hg
    let σ : (DiscCone.nerve (M.restrictOpen U)).obj (op ⦋m.unop.len + 1⦌) :=
      { obj := fun x ↦ ForgetEnrichment.of SSet.{0} (DiscCone.of (M := M.restrictOpen U) (a x))
        map := fun x y ↦
          { app := fun L ↦ ↾fun p ↦ g x y L p
            naturality := fun L L' u ↦ ConcreteCategory.hom_ext _ _ fun p ↦ by
              apply ofConeHom_injective (M := M) (U := U)
              show ofConeHom (g x y L' _) = ofConeHom (DiscConeHom.comap _ (g x y L p))
              rw [ofConeHom_comap, hg, hg]
              exact NatTrans.naturality_apply (f x y) u p }
        map_id := fun x ↦ NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun p ↦ by
          apply ofConeHom_injective (M := M) (U := U)
          refine (hg x x L _).trans ?_
          refine (ConcreteCategory.congr_hom (NatTrans.congr_app (hid x) L) p).trans ?_
          show DiscsAndOpensHom.id M (ofConeObj U (a x)) _ =
            ofConeHom (DiscConeHom.id (M.restrictOpen U) (a x) _)
          cases a x <;> rfl)
        map_comp := fun x y z ↦ NatTrans.ext (funext fun L ↦
          ConcreteCategory.hom_ext _ _ fun p ↦ by
            apply ofConeHom_injective (M := M) (U := U)
            show ofConeHom (g x z L _) = ofConeHom (DiscConeHom.comp (g x y L p.1) (g y z L p.2))
            rw [hg, ofConeHom_comp, hg, hg]
            exact ConcreteCategory.congr_hom (NatTrans.congr_app (hcomp x y z) L) p) }
    refine ⟨⟨σ, ?_, fun i ↦ ?_⟩, Subtype.ext ?_⟩
    · exact ((ha' ⟨⟨Fin.last _⟩⟩).resolve_right fun h ↦ h.1 rfl).2
    · exact ((ha' ⟨⟨i.castSucc⟩⟩).resolve_left fun h ↦ (Fin.castSucc_lt_last i).ne h.1).2
    · refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun x y ↦ (Category.comp_id _).trans ?_
      exact NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun p ↦ hg x y L p)

end DiscsAndOpens

end Canon
