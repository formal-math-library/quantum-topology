import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscSpaceKan
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.LandingFibre

/-!
# The fibres of the discs over a framed manifold

Over a family of discs the discs over a framed manifold are the maps of chains into the space of
framed embeddings of these discs, and those whose embeddings land in given subsets are the maps
with values among the embeddings landing there. So a monotone family of subsets models the fibres
as soon as the embeddings landing in them model the spaces of embeddings.

## Main definitions

* `Canon.DiscCone.vertex`
* `Canon.DiscCone.fibreSliceIso`
* `Canon.DiscCone.fibreUnit`

## Main results

* `Canon.DiscCone.isWeakEquivalence_fibreUnit`, `Canon.DiscCone.isWeakEquivalence_fibreUnit_landing`
* `Canon.DiscCone.isWeakEquivalence_mappingSimplex_fibre`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd)
open SSet.modelCategoryQuillen
open Canon.coherentNerve (point objAt chainValue castHom castHom_heq fibre_obj app_heq_chainValue
  cubePart vertexFibreIso mem_fibre_iff chainOf pathOf point_eq)
open CategoryTheory.SimplicialNerve.HornFilling (pt)

namespace Canon

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : FramedSubmanifold n E}

namespace DiscCone

variable (M) in
/-- An object of the cone category as a vertex of its coherent nerve. -/
noncomputable def vertex (o : Option SegalGamma) : (nerve M) _⦋0⦌ where
  obj _ := ForgetEnrichment.of SSet.{0} (DiscCone.of o : DiscCone M)
  map _ _ := SemiCartesianMonoidalCategory.toUnit _ ≫ eId SSet.{0} (DiscCone.of o : DiscCone M)
  map_id _ := by
    refine NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
  map_comp _ _ _ := NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    (DiscConeHom.id_comp (DiscConeHom.id M o L.unop.len)).symm)

/-- The maps to `M` from a family of discs are the framed embeddings of its discs. -/
noncomputable def embeddingIso (X : SegalGamma) :
    homSpace M (some X) none ≅ FramedEmbeddingFamily.space M X.card where
  hom :=
    { app := fun _ ↦ ↾fun f ↦ match f with | .embedding j => j
      naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun f ↦ by cases f; rfl }
  inv :=
    { app := fun _ ↦ ↾fun j ↦ .embedding j
      naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun f ↦ by cases f; rfl
  inv_hom_id := rfl

theorem eq_of_discsPart_heq {X Y X' Y' : Option SegalGamma} {hX : X.isSome} {hY : Y.isSome}
    {hX' : X'.isSome} {hY' : Y'.isSome} {L : SimplexCategoryᵒᵖ} (eX : X = X') (eY : Y = Y')
    {f : (homSpace M X Y).obj L} {g : (homSpace M X' Y').obj L}
    (h : (discsPart X Y hX hY).app L f ≍ (discsPart X' Y' hX' hY').app L g) : f ≍ g := by
  subst eX eY
  cases f with
  | discs f hf =>
    cases g with
    | discs g hg => cases eq_of_heq h; rfl
  | embedding j => exact absurd hY Bool.false_ne_true
  | apex => exact absurd hX Bool.false_ne_true

/-- A simplex of little discs comes from one simplex of the cone only. -/
theorem toLittleDiscs_injective {m : SimplexCategoryᵒᵖ} {τ τ' : (nerve M).obj m}
    {h : ∀ i, (vertexObj (m := m.unop.len) τ i).isSome}
    {h' : ∀ i, (vertexObj (m := m.unop.len) τ' i).isSome}
    (e : toLittleDiscs τ h = toLittleDiscs τ' h') : τ = τ' := by
  have ho : ∀ a : Fin (m.unop.len + 1), τ.obj ⟨⟨a⟩⟩ = τ'.obj ⟨⟨a⟩⟩ := fun a ↦
    congrArg (ForgetEnrichment.of SSet.{0}) ((Option.some_get (h a)).symm.trans ((congrArg some
      (congrArg (fun σ : (LittleDiscs.nerve n).obj m ↦ (ForgetEnrichment.to SSet.{0}
        (σ.obj ⟨⟨a⟩⟩)).index) e)).trans (Option.some_get (h' a))))
  refine coherentNerve.simplex_ext (C := DiscCone M) ho fun a b L p ↦ ?_
  refine eq_of_discsPart_heq (hX := h a) (hY := h b) (hX' := h' a) (hY' := h' b)
    (congrArg (fun o ↦ (ForgetEnrichment.to SSet.{0} o).obj) (ho a))
    (congrArg (fun o ↦ (ForgetEnrichment.to SSet.{0} o).obj) (ho b)) ?_
  exact CategoryTheory.SimplicialNerve.HornFilling.app_heq_of_eq e p

variable (s : (Δ[0] : SSet.{0}) ⟶ (LittleDiscs.activePart n : SSet.{0}))

/-- The family of discs at a vertex of the active part of little discs. -/
noncomputable abbrev fibreIndex : SegalGamma :=
  LittleDiscs.vertexIndex (SSet.yonedaEquiv s).1 0

variable (M) in
/-- A simplex of the cone over `M` lies over a vertex exactly when its vertices other than `M` are
its family of discs and the maps between them identities. -/
theorem forget_mem_range_iff {m : SimplexCategoryᵒᵖ}
    (σ : (nerve M).obj (op ⦋m.unop.len + 1⦌)) (hσ : IsOverApex σ) :
    (⟨σ, hσ⟩ : (discsOver M).obj m) ∈ (SSet.vertexFibre (discsOverForget M) s).obj m ↔
      (nerve M).map (lastFace m.unop).op σ =
        (nerve M).map (SimplexCategory.const m.unop ⦋0⦌ 0).op (vertex M (some (fibreIndex s))) := by
  let X := fibreIndex s
  have hX : ∀ i, (vertexObj (m := (op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.len)
      (vertex M (some X)) i).isSome := fun _ ↦ rfl
  have hv : toLittleDiscs (vertex M (some X)) hX = (SSet.yonedaEquiv s).1 :=
    coherentNerve.vertex_ext rfl
  have key : ∀ y : (Δ[0] : SSet.{0}).obj m, (s.app m y).1 =
      (LittleDiscs.nerve n).map (SimplexCategory.const m.unop ⦋0⦌ 0).op
        (SSet.yonedaEquiv s).1 := fun y ↦ by
    rw [SSet.eq_of_stdSimplex_zero y
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const m.unop ⦋0⦌ 0))]
    conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply s]
    exact congrArg Subtype.val (SSet.yonedaEquiv_symm_app_objEquiv_symm
      (X := (LittleDiscs.activePart n : SSet.{0})) (SSet.yonedaEquiv s)
      (SimplexCategory.const m.unop ⦋0⦌ 0))
  constructor
  · rintro ⟨y, hy⟩
    refine toLittleDiscs_injective (h := isSome_vertexObj_lastFace hσ) (h' := fun _ ↦ rfl) ?_
    exact (congrArg Subtype.val hy).symm.trans ((key y).trans
      (congrArg ((LittleDiscs.nerve n).map _) hv).symm)
  · intro h
    refine ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const m.unop ⦋0⦌ 0),
      Subtype.ext ((key _).trans ?_)⟩
    refine ((congrArg ((LittleDiscs.nerve n).map _) hv).symm).trans ?_
    exact toLittleDiscs_congr (τ := (nerve M).map _ (vertex M (some X))) h.symm (fun _ ↦ rfl)
      (isSome_vertexObj_lastFace hσ)

variable (M) in
/-- The fibre of the discs over `M` is that of the slice of the cone over `M` at the family of
discs. -/
noncomputable def fibreSliceIso :
    (SSet.vertexFibre (discsOverForget M) s : SSet.{0}) ≅
      (SSet.vertexFibre (SSet.overVertex.forget (vertex M none))
        (SSet.yonedaEquiv.symm (vertex M (some (fibreIndex s)))) : SSet.{0}) where
  hom :=
    { app := fun _ ↦ ↾fun z ↦ ⟨⟨z.1.1, coherentNerve.vertex_ext (congrArg
          (fun o ↦ ForgetEnrichment.of SSet.{0} (DiscCone.of (M := M) o)) z.1.2.1)⟩,
        (mem_fibre_iff (C := DiscCone M) _).1 ((forget_mem_range_iff M s _ z.1.2).1 z.2)⟩
      naturality := fun _ _ _ ↦ rfl }
  inv :=
    { app := fun _ ↦ ↾fun z ↦
        have hz := (mem_fibre_iff (C := DiscCone M) z.1).2 z.2
        have h : IsOverApex z.1.1 :=
          ⟨(congrArg DiscCone.obj (point_eq (C := DiscCone M) z.1 (pt (Fin.last _)) rfl)).symm,
            fun i ↦ Option.isSome_iff_exists.2
              ⟨_, congrArg DiscCone.obj (fibre_obj (C := DiscCone M) hz i)⟩⟩
        ⟨⟨z.1.1, h⟩, (forget_mem_range_iff M s _ h).2 hz⟩
      naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

variable (M) in
/-- The maps to `M` from the family of discs at a vertex, in the cone category. -/
noncomputable abbrev mapsToApex : SSet.{0} :=
  point (C := DiscCone M) (vertex M (some (fibreIndex s))) ⟶[SSet.{0}]
    point (C := DiscCone M) (vertex M none)

variable (M) in
/-- The maps to `M` in the cone category are the spaces of framed embeddings, in any universe
of simplices. -/
noncomputable def embeddingUliftIso :
    SSet.uliftFunctor.{0, 0}.obj (mapsToApex M s) ≅
      FramedEmbeddingFamily.space M (fibreIndex s).card :=
  ({ hom := { app := fun _ ↦ ↾fun x ↦ x.down, naturality := fun _ _ _ ↦ rfl }
     inv := { app := fun _ ↦ ↾fun x ↦ ⟨x⟩, naturality := fun _ _ _ ↦ rfl } } :
    SSet.uliftFunctor.{0, 0}.obj (mapsToApex M s) ≅ mapsToApex M s) ≪≫ embeddingIso (fibreIndex s)

variable (M) in
/-- The fibre over a vertex is the cube space of the maps to `M` from its family of discs. -/
noncomputable def fibreCubeIso :
    (SSet.vertexFibre (discsOverForget M) s : SSet.{0}) ≅
      coherentNerve.cubeSpace (SSet.uliftFunctor.{0, 0}.obj (mapsToApex M s)) :=
  fibreSliceIso M s ≪≫
    vertexFibreIso (C := DiscCone M) (vertex M none) (vertex M (some (fibreIndex s)))

variable (M) in
/-- The embeddings of the discs at a vertex, read in the fibre over it. -/
noncomputable def fibreUnit : FramedEmbeddingFamily.space M (fibreIndex s).card ⟶
    (SSet.vertexFibre (discsOverForget M) s : SSet.{0}) :=
  (embeddingUliftIso M s).inv ≫ coherentNerve.cubeUnit _ ≫ (fibreCubeIso M s).inv

instance kanComplex_mapsToApex :
    SSet.KanComplex (SSet.uliftFunctor.{0, 0}.obj (mapsToApex M s)) :=
  have : IsIso (embeddingUliftIso M s).hom := (embeddingUliftIso M s).isIso_hom
  isFibrant_of_fibration (embeddingUliftIso M s).hom

/-- **Fibres of the discs over a manifold.** The embeddings model the fibre. -/
theorem isWeakEquivalence_fibreUnit : IsWeakEquivalence (fibreUnit M s) :=
  (IsWeakEquivalence.of_isIso (embeddingUliftIso M s).inv).comp
    (coherentNerve.isWeakEquivalence_cubeUnit.comp (.of_isIso (fibreCubeIso M s).inv))

section Landing

variable {F : (discsOver M).Subcomplex} {V : Set M.carrier}
  {Q : ∀ {o o' : Option SegalGamma} {l : ℕ}, DiscConeHom M o o' l → Prop}
  (hQ : ∀ (X : SegalGamma) (l : ℕ) (j : FramedEmbeddingFamily M X.card l),
    Q (.embedding j) ↔ ∀ i x p, j.toFun i x p ∈ V)
  (hF : ∀ (m : SimplexCategoryᵒᵖ) (σ : (discsOver M).obj m), σ ∈ F.obj m ↔
    ∀ (z w : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1 + 1))))
      (_ : w.as.down = Fin.last _) (_ : z.as.down ≠ Fin.last _) (L : SimplexCategoryᵒᵖ)
      (p : (CategoryTheory.nerve (z ⟶ w)).obj L),
      Q (show DiscConeHom M (vertexObj σ.1 z.as.down) (vertexObj σ.1 w.as.down) L.unop.len
        from (σ.1.map z w).app L p))

include hQ hF

/-- The simplices of a fibre with discs landing in a subset are the maps of chains into the
embeddings landing there. -/
theorem preimage_vertexFibre_eq :
    F.preimage (SSet.vertexFibre (discsOverForget M) s).ι =
      (cubePart ((FramedEmbeddingFamily.landing M (fibreIndex s).card V).preimage
        (embeddingUliftIso M s).hom)).preimage (fibreCubeIso M s).hom := by
  let X := fibreIndex s
  have key : ∀ {o o' : Option SegalGamma} {l : ℕ} (_ : o = some X) (_ : o' = none)
      (f : DiscConeHom M o o' l) (g : DiscConeHom M (some X) none l), f ≍ g → (Q f ↔ Q g) := by
    intro o o' l eo eo' f g hfg
    subst eo eo'
    rw [eq_of_heq hfg]
  refine Subfunctor.ext (funext fun m ↦ Set.ext fun z ↦ ?_)
  let σ := ((fibreSliceIso M s).hom.app m z).1
  have hσ : σ ∈ (coherentNerve.fibre (C := DiscCone M) (vertex M none)
      (vertex M (some X))).obj m := (mem_fibre_iff _).2 ((fibreSliceIso M s).hom.app m z).2
  have hval : ∀ L (T : coherentNerve.Chain.{0} m.unop L),
      Q (show DiscConeHom M (some X) none L.unop.len from chainValue hσ T) ↔
        (⟨chainValue hσ T⟩ : (SSet.uliftFunctor.{0, 0}.obj (mapsToApex M s)).obj L) ∈
          ((FramedEmbeddingFamily.landing M (fibreIndex s).card V).preimage
            (embeddingUliftIso M s).hom).obj L := by
    intro L T
    generalize hf : (show DiscConeHom M (some X) none L.unop.len from chainValue hσ T) = f
    change Q f ↔ (embeddingIso X).hom.app L (show DiscConeHom M (some X) none L.unop.len
      from chainValue hσ T) ∈ (FramedEmbeddingFamily.landing M X.card V).obj L
    rw [hf]
    cases f with
    | embedding j => exact hQ X _ j
  refine (hF m z.1).trans ?_
  constructor
  · intro hz L T
    refine (hval L T).1 ?_
    refine (key ?_ ?_ _ _ (castHom_heq _ _ _).symm).1
      (hz (pt (T.top 0).castSucc) (pt (Fin.last _)) rfl (Fin.castSucc_lt_last _).ne L (pathOf T))
    · exact congrArg DiscCone.obj (fibre_obj hσ _)
    · exact (congrArg DiscCone.obj (point_eq σ (pt (Fin.last _)) rfl)).symm
  · intro hz a b hb ha L p
    obtain ⟨⟨a⟩⟩ := a
    obtain ⟨⟨b⟩⟩ := b
    obtain rfl : b = Fin.last _ := hb
    obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 ha
    refine (key ?_ ?_ _ _ (app_heq_chainValue hσ p)).2 ((hval L (chainOf p)).2 (hz L _))
    · exact congrArg DiscCone.obj (fibre_obj hσ a)
    · exact (congrArg DiscCone.obj (point_eq σ (pt (Fin.last _)) rfl)).symm

/-- The embeddings landing in the subset go into the subcomplex. -/
theorem landing_le_preimage_fibreUnit :
    FramedEmbeddingFamily.landing M (fibreIndex s).card V ≤
      (F.preimage (SSet.vertexFibre (discsOverForget M) s).ι).preimage (fibreUnit M s) := by
  rw [preimage_vertexFibre_eq s hQ hF]
  intro m x hx
  change (fibreCubeIso M s).hom.app m ((fibreCubeIso M s).inv.app m _) ∈ (cubePart _).obj m
  refine (congrArg (· ∈ _) (((fibreCubeIso M s).app m).toEquiv.apply_symm_apply _)).mpr ?_
  intro l T
  refine Subfunctor.map _ (SSet.stdSimplex.objEquiv.{0}
    ((coherentNerve.lastVertex.app m.unop).app l T)).op ?_
  exact (congrArg (· ∈ _)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (embeddingUliftIso M s).inv_hom_id m) x)).mpr hx

/-- The embeddings landing in the subset model the part of the fibre in the subcomplex. -/
theorem isWeakEquivalence_fibreUnit_landing :
    IsWeakEquivalence (SSet.Subcomplex.lift
      ((FramedEmbeddingFamily.landing M (fibreIndex s).card V).ι ≫ fibreUnit M s)
      (B := F.preimage (SSet.vertexFibre (discsOverForget M) s).ι) (by
        rintro m - ⟨x, rfl⟩
        exact landing_le_preimage_fibreUnit s hQ hF m x.2)) := by
  let ψ := embeddingUliftIso M s
  let Φ := fibreCubeIso M s
  let P := (FramedEmbeddingFamily.landing M (fibreIndex s).card V).preimage ψ.hom
  have hψ : ∀ m x, ψ.hom.app m (ψ.inv.app m x) = x := fun m x ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app ψ.inv_hom_id m) x
  have hΦ : ∀ m x, Φ.hom.app m (Φ.inv.app m x) = x := fun m x ↦
    (Φ.app m).toEquiv.apply_symm_apply x
  have hFP := preimage_vertexFibre_eq s hQ hF
  let u : (FramedEmbeddingFamily.landing M (fibreIndex s).card V : SSet.{0}) ⟶ (P : SSet.{0}) :=
    { app := fun m ↦ ↾fun x ↦ ⟨ψ.inv.app m x.1, (congrArg (· ∈ _) (hψ m x.1)).mpr x.2⟩
      naturality := fun _ _ v ↦ ConcreteCategory.hom_ext _ _ fun x ↦
        Subtype.ext (NatTrans.naturality_apply ψ.inv v x.1) }
  let w : (cubePart P : SSet.{0}) ⟶
      (F.preimage (SSet.vertexFibre (discsOverForget M) s).ι : SSet.{0}) :=
    { app := fun m ↦ ↾fun z ↦ ⟨Φ.inv.app m z.1, by
        rw [hFP]
        exact (congrArg (· ∈ _) (hΦ m z.1)).mpr z.2⟩
      naturality := fun _ _ v ↦ ConcreteCategory.hom_ext _ _ fun z ↦
        Subtype.ext (NatTrans.naturality_apply Φ.inv v z.1) }
  have : IsIso u := by
    have : ∀ m, IsIso (u.app m) := fun m ↦ (isIso_iff_bijective _).2
      ⟨fun a b hab ↦ Subtype.ext ((ψ.app m).toEquiv.symm.injective (congrArg Subtype.val hab :)),
        fun b ↦ ⟨⟨ψ.hom.app m b.1, b.2⟩,
          Subtype.ext ((ψ.app m).toEquiv.symm_apply_apply b.1)⟩⟩
    exact NatIso.isIso_of_isIso_app u
  have : IsIso w := by
    have : ∀ m, IsIso (w.app m) := fun m ↦ (isIso_iff_bijective _).2
      ⟨fun a b hab ↦ Subtype.ext ((Φ.app m).toEquiv.symm.injective (congrArg Subtype.val hab :)),
        fun b ↦ ⟨⟨Φ.hom.app m b.1, (Set.ext_iff.1 (congrArg (fun A ↦ Subfunctor.obj A m) hFP)
          b.1).1 b.2⟩, Subtype.ext ((Φ.app m).toEquiv.symm_apply_apply b.1)⟩⟩
    exact NatIso.isIso_of_isIso_app w
  have : SSet.KanComplex (P : SSet.{0}) := isFibrant_of_fibration (inv u)
  have : IsIso (coherentNerve.cubePartIso P).hom := (coherentNerve.cubePartIso P).isIso_hom
  have h := (IsWeakEquivalence.of_isIso u).comp (coherentNerve.isWeakEquivalence_cubeUnit.comp
    ((IsWeakEquivalence.of_isIso (coherentNerve.cubePartIso P).hom).comp (.of_isIso w)))
  have e₁ : u ≫ P.ι = (FramedEmbeddingFamily.landing M (fibreIndex s).card V).ι ≫ ψ.inv := rfl
  have e₂ : coherentNerve.cubeUnit (P : SSet.{0}) ≫ (coherentNerve.cubePartIso P).hom ≫
      (cubePart P).ι = P.ι ≫ coherentNerve.cubeUnit _ := rfl
  have e₃ : w ≫ (F.preimage (SSet.vertexFibre (discsOverForget M) s).ι).ι =
      (cubePart P).ι ≫ Φ.inv := rfl
  refine (congrArg IsWeakEquivalence ((cancel_mono
    (F.preimage (SSet.vertexFibre (discsOverForget M) s).ι).ι).1 ?_)).mp h
  simp only [Category.assoc, e₃, reassoc_of% e₂, reassoc_of% e₁, fibreUnit]
  rfl

end Landing

/-- For subcomplexes cut out by the discs landing in the members of a monotone family of subsets,
the mapping simplex models the fibre over a vertex as soon as that of the embeddings landing in
them models the space of embeddings. -/
theorem isWeakEquivalence_mappingSimplex_fibre {T : SSet.{0}}
    (F : T _⦋0⦌ → (discsOver M).Subcomplex) (V : T _⦋0⦌ → Set M.carrier)
    (Q : T _⦋0⦌ → ∀ {o o' : Option SegalGamma} {l : ℕ}, DiscConeHom M o o' l → Prop)
    (hQ : ∀ t (X : SegalGamma) (l : ℕ) (j : FramedEmbeddingFamily M X.card l),
      Q t (.embedding j) ↔ ∀ i x p, j.toFun i x p ∈ V t)
    (hF : ∀ t (m : SimplexCategoryᵒᵖ) (σ : (discsOver M).obj m), σ ∈ (F t).obj m ↔
      ∀ (z w : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1 + 1))))
        (_ : w.as.down = Fin.last _) (_ : z.as.down ≠ Fin.last _) (L : SimplexCategoryᵒᵖ)
        (p : (CategoryTheory.nerve (z ⟶ w)).obj L),
        Q t (show DiscConeHom M (vertexObj σ.1 z.as.down) (vertexObj σ.1 w.as.down) L.unop.len
          from (σ.1.map z w).app L p))
    (hV : ∀ e : T _⦋1⦌, V (T.δ 1 e) ⊆ V (T.δ 0 e))
    (h : IsWeakEquivalence ((SSet.mappingSimplex fun t ↦
      FramedEmbeddingFamily.landing M (fibreIndex s).card (V t)).ι ≫ snd T _)) :
    IsWeakEquivalence ((SSet.mappingSimplex fun t ↦
      (F t).preimage (SSet.vertexFibre (discsOverForget M) s).ι).ι ≫ snd T _) := by
  refine (SSet.mappingSimplex.isWeakEquivalence_snd_iff_of_map
    (fun t ↦ landing_le_preimage_fibreUnit s (hQ t) (hF t))
    (fun e ↦ FramedEmbeddingFamily.landing_mono (hV e)) (fun e ↦ ?_)
    (isWeakEquivalence_fibreUnit s) fun t ↦
      isWeakEquivalence_fibreUnit_landing s (hQ t) (hF t)).1 h
  dsimp only
  rw [preimage_vertexFibre_eq s (hQ _) (hF _), preimage_vertexFibre_eq s (hQ _) (hF _)]
  exact fun m z hz l T ↦ FramedEmbeddingFamily.landing_mono (hV e) l (hz l T)

end DiscCone

end Canon
