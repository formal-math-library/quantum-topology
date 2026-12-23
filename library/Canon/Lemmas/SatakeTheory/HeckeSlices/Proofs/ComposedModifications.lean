import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.LoopFrames

/-!
# Composites of modifications

A modification of the source of a modification of a bundle is a modification of the bundle.  If both
are given by loops in frames on a disc, the composite is given by their product.

## Main definitions

* `LanglandsStatement.Modification.comp`: the composite.

## Main results

* `LanglandsStatement.Modification.commSq_comp`: maps of the sources.
* `SatakeTheory.HeckeSlices.IsLoopFrame.comp`: frames of the composite.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor HopfAlgebra ClassicalLanglands LanglandsStatement

namespace LanglandsStatement.Modification

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {I : Type u} [Fintype I] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {R : Type u} [CommRing R] [Algebra k R]
  {A : Type u} [CommRing A] [Algebra k A] {B : Type u} [CommRing B] [Algebra k B]
  {B' : Type u} [CommRing B'] [Algebra k B']
  {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {P : SchemeTorsor G (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}

variable (x) in
/-- The complement of the graphs, for a composite of maps of the parameters. -/
def complementComp (f : R →ₐ[k] A) (g : A →ₐ[k] B) :
    graphsComplement (paramTuple x (g.comp f)) ⟶ graphsComplement (paramTuple (paramTuple x f) g) :=
  graphsComplementMap (𝟙 _) _ _ fun j ↦ (paramTuple_comp rfl j).trans (Category.id_comp _).symm

theorem complementComp_ι (f : R →ₐ[k] A) (g : A →ₐ[k] B) :
    complementComp x f g ≫ graphsComplementι (paramTuple (paramTuple x f) g) =
      graphsComplementι (paramTuple x (g.comp f)) :=
  (graphsComplementMap_ι ..).trans (by rw [MonoidalCategory.whiskerLeft_id, Category.comp_id])

variable (M : Modification A x P)

/-- The inverse images of the source and the target of a modification off the graphs. -/
def offComp (g : A →ₐ[k] B) : MapOver (complementComp x M.map g)
    (P.pullback (offToBase x (g.comp M.map)))
      (M.source.pullback (offToBase (paramTuple x M.map) g)) :=
  (MapOver.ofPullback M.source _).lift ((offMap x P rfl).compOver M.off (complementMap_ι x rfl)) _
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (complementComp_ι M.map g)))

theorem offComp_fst (g : A →ₐ[k] B) : (M.offComp g).hom ≫ M.source.pullbackFst _ =
    (offMap x P (f' := g.comp M.map) rfl).hom ≫ M.off.hom :=
  MapOver.lift_hom_fst ..

/-- **The composite of two modifications.** -/
def comp (M₁ : Modification B (paramTuple x M.map) M.source) : Modification B x P where
  map := M₁.map.comp M.map
  source := M₁.source
  off := (M.offComp M₁.map).compOver M₁.off (complementComp_ι M.map M₁.map)

theorem offComp_offMap {g : A →ₐ[k] B} {g' : A →ₐ[k] B'} {f : B →ₐ[k] B'} (hf : f.comp g = g')
    (h : f.comp (g.comp M.map) = g'.comp M.map) :
    (M.offComp g').hom ≫ (offMap _ _ hf).hom = (offMap x P h).hom ≫ (M.offComp g).hom := by
  have h₁ : complementComp x M.map g' ≫ complementMap (paramTuple x M.map) hf =
      complementMap x h ≫ complementComp x M.map g := by
    refine graphsComplement.hom_ext ?_
    rw [Category.assoc, complementMap_ι, ← Category.assoc, complementComp_ι, Category.assoc,
      complementComp_ι, complementMap_ι]
  refine (M.source.isPullback_pullbackFst _).hom_ext ?_ ?_
  · rw [Category.assoc, offMap_hom_fst, offComp_fst, Category.assoc, offComp_fst, ← Category.assoc,
      offMap_comp rfl h (by rw [← hf, AlgHom.comp_assoc])]
    subst hf
    rfl
  · rw [Category.assoc, (offMap _ _ hf).isPullback.w, ← Category.assoc,
      (M.offComp g').isPullback.w, Category.assoc, h₁, Category.assoc,
      (M.offComp g).isPullback.w, ← Category.assoc, ← Category.assoc, (offMap x P h).isPullback.w]

theorem commSq_offComp (M₁ : Modification B (paramTuple x M.map) M.source) :
    CommSq (M.offComp M₁.map).hom (M.comp M₁).off.hom M₁.off.hom (𝟙 _) := by
  have : CommSq (M.offComp M₁.map).hom ((M.offComp M₁.map).hom ≫ M₁.off.hom) M₁.off.hom (𝟙 _) :=
    ⟨(Category.comp_id _).symm⟩
  exact this

/-- Maps of sources are maps for the composites. -/
theorem commSq_comp {M₁ : Modification B (paramTuple x M.map) M.source}
    {M₁' : Modification B' (paramTuple x M.map) M.source} {f : B →ₐ[k] B'}
    (hf : f.comp M₁.map = M₁'.map) {n : MapOver (X ◁ algHomEquivSpec f) M₁'.source M₁.source}
    (hn : M₁'.off.hom ≫ n.hom = (offMap _ _ hf).hom ≫ M₁.off.hom)
    (h : f.comp (M₁.map.comp M.map) = M₁'.map.comp M.map) :
    CommSq (M.comp M₁').off.hom (offMap x P h).hom n.hom (M.comp M₁).off.hom := by
  have : CommSq ((M.offComp M₁'.map).hom ≫ M₁'.off.hom) (offMap x P h).hom n.hom
      ((M.offComp M₁.map).hom ≫ M₁.off.hom) :=
    ⟨by rw [Category.assoc, hn, ← Category.assoc, M.offComp_offMap hf h, Category.assoc]⟩
  exact this

end LanglandsStatement.Modification

namespace SatakeTheory.HeckeSlices

open LanglandsStatement.Modification

section Torsors

open scoped MonObj

variable {S : Scheme.{u}} {G Y Y' Y₀ T₀ T₁ D D₀ : Over S} [GrpObj G] {Q : SchemeTorsor G Y}
  {Q₀ : SchemeTorsor G Y₀} {S₀ : SchemeTorsor G T₀} {S₁ : SchemeTorsor G T₁} {f : Y' ⟶ T₀}
  {j : Y ⟶ Y'} {i : Y ⟶ Y₀} {i₀ : Y₀ ⟶ T₀} {i₁ : Y' ⟶ T₁}

/-- Sections of torsors that are identified on parts of their bases, up to points of the group. -/
theorem eq_lift_mul_act {L : MapOver j Q (S₀.pullback f)} {m : MapOver i Q Q₀}
    {n₀ : MapOver i₀ Q₀ S₀} {n₁ : MapOver i₁ (S₀.pullback f) S₁}
    (hL : CommSq L.hom m.hom (S₀.pullbackFst f) n₀.hom) {n : Q.tot ⟶ S₁.tot}
    (hn : CommSq L.hom n n₁.hom (𝟙 _)) {d : D ⟶ D₀} {o : D ⟶ Q.tot} {o₀ : D₀ ⟶ Q₀.tot}
    (ho : CommSq o d m.hom o₀) {c₀ : D₀ ⟶ G} {c : D ⟶ G} (hc : d ≫ c₀ = c)
    {t : D ⟶ (S₀.pullback f).tot}
    (h₁ : CommSq t d (S₀.pullbackFst f) (lift (o₀ ≫ n₀.hom) c₀ ≫ S₀.act))
    {q : D ⟶ Y} (hq : CommSq o q Q.proj (𝟙 _)) (h₂ : CommSq t q (S₀.pullback f).proj j)
    {b : D ⟶ G} {r : D ⟶ S₁.tot} (hr : CommSq (lift (t ≫ n₁.hom) b) r S₁.act (𝟙 _)) {a : D ⟶ G}
    (ha : a = c * b) :
    r = lift (o ≫ n) a ≫ S₁.act := by
  have h : t = lift (o ≫ L.hom) c ≫ (S₀.pullback f).act := by
    refine (S₀.isPullback_pullbackFst f).hom_ext (h₁.w.trans (Eq.trans ?_
      (act_lift_mapOver (MapOver.ofPullback S₀ f) _ _).symm)) (h₂.w.trans (Eq.trans ?_
        (act_lift_proj _ _ _).symm))
    · have h₃ : (o ≫ L.hom) ≫ (MapOver.ofPullback S₀ f).hom = d ≫ o₀ ≫ n₀.hom := by
        rw [Category.assoc, ← Category.assoc d, ← ho.w, Category.assoc]
        exact congrArg (o ≫ ·) hL.w
      rw [h₃, ← hc, ← comp_lift, Category.assoc]
    · rw [Category.assoc, L.isPullback.w, ← Category.assoc, hq.w, Category.comp_id]
  rw [ha, S₁.action.act_mul]
  have h₄ := hr.w
  rw [Category.comp_id] at h₄
  rw [← h₄, h, act_lift_mapOver, Category.assoc, hn.w, Category.comp_id]

end Torsors

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens}
  {s : Γ(X.left, V)} {hV : IsAffineOpen V} {hs : IsCoordinate X.hom s} {R A B : CommAlgCat.{u} k}
  {x : specOver R ⟶ X} {hx : ⊤ ≤ x.left ⁻¹ᵁ V}
  {P : SchemeTorsor (hopfGroup k H) (X ⊗ specOver R)}
  {σ : DiscFrame hV hs hx P} {M : Modification A (oneTuple x) P} {g : LoopGroup k H A}
  {τ : discOver k A ⟶ M.source.tot} (hτ : IsLoopFrame σ M g τ)
  (M₁ : Modification B (oneTuple (paramTuple (oneTuple x) M.map ⟨⟩)) M.source)

/-- The disc depends on the point only. -/
theorem seriesDisc_congr {A : CommAlgCat.{u} k} {q q' : specOver A ⟶ X} (h : q = q')
    (hq : ⊤ ≤ q.left ⁻¹ᵁ V) (hq' : ⊤ ≤ q'.left ⁻¹ᵁ V) :
    seriesDisc hV hs hq = seriesDisc hV hs hq' := by
  subst h
  rfl

theorem offFrame_fst_comp :
    offFrame (hx := le_preimage_paramTuple hx M.map) ⟨τ, hτ.comp_proj⟩ M₁ ≫
        M.source.pullbackFst (offToBase (paramTuple (oneTuple x) M.map) M₁.map) =
      puncturedDiscOverMap (R := A) (S := B) (CommAlgCat.ofHom M₁.map) ≫
        lift (offFrame σ M ≫ M.off.hom) (loopSection k H A g) ≫ M.source.act := by
  refine (offFrame_fst _ M₁).trans ((inclusion_comp _ rfl).trans (congrArg (_ ≫ ·) ?_))
  exact hτ.comp_eq

theorem paramOff_comp_eq : paramOff hV hs (le_preimage_paramTuple hx M.map) M₁.map =
    paramOff hV hs hx (M₁.map.comp M.map) ≫ complementComp (oneTuple x) M.map M₁.map := by
  refine graphsComplement.hom_ext ?_
  rw [Category.assoc, complementComp_ι, paramOff_ι, paramOff_ι]
  exact congrArg (_ ≫ ·) (seriesDisc_congr (paramTuple_comp (x := oneTuple x) (f := M.map)
    (g := M₁.map) rfl ⟨⟩).symm _ _)

theorem commSq_offFrame_proj : CommSq (offFrame (hx := le_preimage_paramTuple hx M.map)
      ⟨τ, hτ.comp_proj⟩ M₁) (paramOff hV hs hx (M₁.map.comp M.map))
    (M.source.pullback (offToBase (paramTuple (oneTuple x) M.map) M₁.map)).proj
    (complementComp (oneTuple x) M.map M₁.map) := by
  have h₁ := offFrame_proj (hx := le_preimage_paramTuple hx M.map) ⟨τ, hτ.comp_proj⟩ M₁
  have h₂ := paramOff_comp_eq (hV := hV) (hs := hs) (hx := hx) M₁
  rw [h₂] at h₁
  exact ⟨h₁⟩

/-- **Frames of composites** of modifications by loops. -/
theorem IsLoopFrame.comp {γ : LoopGroup k H B} {τ₁ : discOver k B ⟶ M₁.source.tot}
    (h : IsLoopFrame (hx := le_preimage_paramTuple hx M.map) ⟨τ, hτ.comp_proj⟩ M₁ γ τ₁) :
    IsLoopFrame σ (M.comp M₁) (pointsMap k H (LaurentSeries.mapCoeffAlgHom M₁.map) g * γ) τ₁ where
  comp_proj := by
    have h₁ : CommSq τ₁ (seriesDisc hV hs (le_preimage_paramTuple (le_preimage_paramTuple hx M.map)
      M₁.map)) M₁.source.proj (𝟙 _) := ⟨h.comp_proj.trans (Category.comp_id _).symm⟩
    rw [seriesDisc_congr (paramTuple_comp (x := oneTuple x) (f := M.map) (g := M₁.map) rfl ⟨⟩).symm
      _ (le_preimage_paramTuple hx (M₁.map.comp M.map))] at h₁
    have h₂ : CommSq τ₁ (seriesDisc hV hs (le_preimage_paramTuple hx (M.comp M₁).map))
      (M.comp M₁).source.proj (𝟙 _) := h₁
    exact h₂.w.trans (Category.comp_id _)
  comp_eq := by
    have h₀ := h.comp_eq
    rw [sourceFrame] at h₀ ⊢
    have h₁ := CommSq.mk (M.offComp_fst M₁.map)
    have h₂ := CommSq.mk
      (offFrame_offMap σ (M := M) (M' := M.comp M₁) (g := CommAlgCat.ofHom M₁.map) rfl)
    have h₃ := CommSq.mk (offFrame_fst_comp hτ M₁)
    have h₄ := CommSq.mk (h₀.symm.trans (Category.comp_id _).symm)
    have h₅ := CommSq.mk ((offFrame_proj σ (M.comp M₁)).trans (Category.comp_id _).symm)
    have h₆ := commSq_offFrame_proj hτ M₁
    exact eq_lift_mul_act (D := puncturedDiscOver k B) (D₀ := puncturedDiscOver k A)
      (S₁ := (M.comp M₁).source) (Q := P.pullback (offToBase (oneTuple x) (M.comp M₁).map))
      (L := M.offComp M₁.map) (m := offMap (oneTuple x) P rfl) (n₀ := M.off) (n₁ := M₁.off)
      h₁ (M.commSq_offComp M₁) h₂
      (puncturedDiscOverMap_loopSection k H (CommAlgCat.ofHom M₁.map) g)
      (t := offFrame (hx := le_preimage_paramTuple hx M.map) ⟨τ, hτ.comp_proj⟩ M₁)
      h₃ h₅ h₆ h₄ (loopSection_mul k H B _ _)

variable [Algebra.FinitePresentation k H]

/-- **Classes of composites** of modifications by loops. -/
theorem modificationClass_comp {γ : LoopGroup k H B}
    (h : modificationClass (hx := le_preimage_paramTuple hx M.map) ⟨τ, hτ.comp_proj⟩ M₁ =
      loopTorsorClass k H B γ) : modificationClass σ (M.comp M₁) =
        loopTorsorClass k H B (pointsMap k H (LaurentSeries.mapCoeffAlgHom M₁.map) g * γ) := by
  obtain ⟨τ₁, h₁⟩ := (exists_isLoopFrame_iff _ M₁).2 h
  exact (exists_isLoopFrame_iff σ (M.comp M₁)).1 ⟨τ₁, hτ.comp M₁ h₁⟩

end SatakeTheory.HeckeSlices

end
