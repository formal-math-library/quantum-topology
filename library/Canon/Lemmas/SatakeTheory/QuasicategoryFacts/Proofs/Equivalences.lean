import Canon.Bridge.Proofs.FactorizationHomology.Finality.LandingTerminal
import Canon.Bridge.Proofs.InfinityCat.ChainColimit.Fibre
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.Extension

/-!
# Invertible edges, equivalent maps and trivial fibrations

An edge of a product of two simplicial sets is invertible if both its components are, and two maps
into the product are equivalent if their components are.  A trivial fibration is a categorical
equivalence, categorical equivalences reflect invertible edges, and the edge between the apexes of
two colimit cocones of one diagram is invertible.

## Main results

* `SatakeTheory.QuasicategoryFacts.isEquivalenceEdge_prod`: invertible edges of a product.
* `SatakeTheory.QuasicategoryFacts.areEquivalentMaps_prod`: equivalent maps into a product.
* `SatakeTheory.QuasicategoryFacts.rlp_pathStart`: the start of a path lifts.
* `SatakeTheory.QuasicategoryFacts.isEquivalenceEdge_of_isColimitCylinder`: two colimit cocones.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

namespace SatakeTheory.QuasicategoryFacts

variable {A X Y : SSet.{u}}

/-- An edge of a product of two is invertible if both its components are. -/
theorem isEquivalenceEdge_prod {e : (X ⊗ Y) _⦋1⦌}
    (h₁ : IsEquivalenceEdge_o (Edge.mk' ((fst X Y).app _ e)))
    (h₂ : IsEquivalenceEdge_o (Edge.mk' ((snd X Y).app _ e))) :
    IsEquivalenceEdge_o (Edge.mk' e) := by
  obtain ⟨I⟩ := h₁
  obtain ⟨J⟩ := h₂
  exact ⟨
    { inv := .mk (I.inv.edge, J.inv.edge) (Prod.ext I.inv.src_eq J.inv.src_eq)
        (Prod.ext I.inv.tgt_eq J.inv.tgt_eq)
      homInvId := .mk (I.homInvId.simplex, J.homInvId.simplex)
        (Prod.ext I.homInvId.d₂ J.homInvId.d₂) (Prod.ext I.homInvId.d₀ J.homInvId.d₀)
        (Prod.ext I.homInvId.d₁ J.homInvId.d₁)
      invHomId := .mk (I.invHomId.simplex, J.invHomId.simplex)
        (Prod.ext I.invHomId.d₂ J.invHomId.d₂) (Prod.ext I.invHomId.d₀ J.invHomId.d₀)
        (Prod.ext I.invHomId.d₁ J.invHomId.d₁) }⟩

/-- Equivalent maps stay equivalent when paired with a third. -/
theorem areEquivalentMaps_lift {f g : A ⟶ X} (h : AreEquivalentMaps f g) (r : A ⟶ Y) :
    AreEquivalentMaps (lift f r) (lift g r) := by
  induction h with
  | rel f g h =>
    obtain ⟨H, hH⟩ := h
    refine .of_homotopy
      { h := lift H.h (fst A Δ[1] ≫ r)
        rel := by ext _ ⟨⟨_, h⟩, _⟩ <;> exact h.elim
        h₀ := CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
        h₁ := CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp) } fun x => ?_
    obtain ⟨I⟩ := isEquivalenceEdge_prod (e := ((H.track x).edge, Y.σ 0 (r.app _ x)))
      ((hH x).map fun I => I.ofEq rfl) ⟨(Edge.InvStruct.invStructId (r.app _ x)).ofEq rfl⟩
    exact ⟨I.ofEq (Prod.ext rfl (Edge.ext_iff.1 (Edge.map_id x r)).symm)⟩
  | refl f => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Maps into a product of two are equivalent if both their components are. -/
theorem areEquivalentMaps_prod {p q : A ⟶ X ⊗ Y}
    (h₁ : AreEquivalentMaps (p ≫ fst X Y) (q ≫ fst X Y))
    (h₂ : AreEquivalentMaps (p ≫ snd X Y) (q ≫ snd X Y)) : AreEquivalentMaps p q := by
  have h := (areEquivalentMaps_lift h₂ (q ≫ fst X Y)).postcomp (lift (snd Y X) (fst Y X))
  simpa using (areEquivalentMaps_lift h₁ (p ≫ snd X Y)).trans (by simpa using h)

/-- A map equivalent to a categorical equivalence is one. -/
theorem isCategoricalEquivalence_of_areEquivalentMaps_left [Quasicategory X] [Quasicategory Y]
    {f g : X ⟶ Y} (hf : IsCategoricalEquivalence_o f) (h : AreEquivalentMaps f g) :
    IsCategoricalEquivalence_o g := by
  obtain ⟨r, ⟨η, hη⟩, ⟨ε, hε⟩⟩ := hf
  exact isCategoricalEquivalence_of_areEquivalentMaps r
    ((h.symm.postcomp r).trans (AreEquivalentMaps.of_homotopy η hη).symm)
    ((h.symm.precomp r).trans (.of_homotopy ε hε))

/-- A categorical equivalence of a quasicategory reflects invertible edges. -/
theorem isEquivalenceEdge_app_iff [Quasicategory X] {f : X ⟶ Y}
    (hf : IsCategoricalEquivalence_o f) (e : X _⦋1⦌) :
    IsEquivalenceEdge_o (Edge.mk' (f.app _ e)) ↔ IsEquivalenceEdge_o (Edge.mk' e) := by
  refine ⟨fun ⟨I⟩ => ?_, fun ⟨I⟩ => ⟨(I.map f).ofEq rfl⟩⟩
  obtain ⟨r, ⟨η, hη⟩, -⟩ := hf
  obtain ⟨η, hη⟩ := hη.exists_reverse
  have h := hη.cylinder.isEquivalenceEdge_atTime_one e
    (by rw [η.atTime_zero_cylinder]; exact ⟨(I.map r).ofEq rfl⟩)
  rwa [η.atTime_one_cylinder] at h

/-- Maps to a finite family of simplicial sets that form a categorical equivalence do so after
reindexing along isomorphisms. -/
theorem isCategoricalEquivalence_reindex {ι κ : Type} {A : κ → SSet.{u}} {B : ι → SSet.{u}}
    {f : ∀ c, X ⟶ A c} (h : IsCategoricalEquivalence_o (Pi.lift f)) (e : ι ≃ κ)
    (w : ∀ i, A (e i) ≅ B i) :
    IsCategoricalEquivalence_o (Pi.lift fun i ↦ f (e i) ≫ (w i).hom) := by
  have hj : Pi.lift (fun i ↦ f (e i) ≫ (w i).hom) = Pi.lift f ≫ (Pi.whiskerEquiv e w).inv :=
    Pi.hom_ext _ _ fun i => by simp
  exact hj ▸ h.comp_isIso _

section Lifts

variable {p : X ⟶ Y} (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p)

include hp

/-- The source of a trivial fibration to a quasicategory is one. -/
theorem quasicategory_of_rlp [Quasicategory Y] : Quasicategory X where
  hornFilling' n i σ h₀ hn := by
    obtain ⟨τ, hτ⟩ := Quasicategory.hornFilling h₀ hn (σ ≫ p)
    have := hp (Λ[n + 2, i] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι (.infer_property _)
    have sq : CommSq σ (Λ[n + 2, i] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι p τ := ⟨hτ⟩
    exact ⟨sq.lift, sq.fac_left.symm⟩

/-- A trivial fibration is a categorical equivalence. -/
theorem isCategoricalEquivalence_of_rlp : IsCategoricalEquivalence_o p := by
  obtain ⟨l, hl⟩ := exists_hom_of_rlp hp (𝟙 Y)
  obtain ⟨H, hH⟩ := exists_homotopy_of_rlp hp (Homotopy.constant p) (Category.id_comp p)
    (show (p ≫ l) ≫ p = p by rw [Category.assoc, hl, Category.comp_id])
  refine ⟨l, ⟨H, .of_rlp hp hH (Homotopy.isInvertible_constant p)⟩, ?_⟩
  rw [hl]
  exact ⟨Homotopy.constant _, Homotopy.isInvertible_constant _⟩

end Lifts

/-- The start of an invertible path has the right lifting property against all monomorphisms. -/
theorem rlp_pathStart [Quasicategory Y] (f : X ⟶ Y) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (pathStart f) := by
  intro A B i hi
  have : Mono i := hi
  have : HasLiftingProperty (Subcomplex.range i).ι (pathStart f) := by
    constructor
    intro a b sq
    obtain ⟨H, hH, hH'⟩ := exists_homotopy_pathSpace a
    obtain ⟨K, hK₀, hK, hK'⟩ := exists_cylinder_extension hasEquivalenceHornFillers
      (Subcomplex.range i) (b ≫ f) H.cylinder hH.cylinder
      (H.atTime_zero_cylinder.trans (by rw [← Category.assoc, sq.w, Category.assoc]))
    let L : Homotopy (b ≫ f) (atTime 1 B ≫ K) :=
      Homotopy.ofCylinder (lift (snd B Δ[1]) (fst B Δ[1]) ≫ K) hK₀ rfl
    have hL : L.IsInvertible := fun x => isEquivalenceEdge_of_edge_eq
      (e := Edge.mk' (cylinderEdge K x)) (congrArg (fun s => K.app (op ⦋1⦌) (s, B.σ 0 x))
        (by ext k : 1; fin_cases k <;> rfl : stdSimplex.objEquiv.symm (𝟙 _) =
          (stdSimplex.objMk₁ 1 : (Δ[1] : SSet.{u}) _⦋1⦌))) (hK' x)
    obtain ⟨l, hl, -, hl'⟩ := exists_hom_pathSpace b L hL
    have hLH : (Subcomplex.range i).ι ▷ Δ[1] ≫ L.h = H.h := by
      have h : lift (snd _ _) (fst _ _) ≫ (Δ[1] : SSet.{u}) ◁ (Subcomplex.range i).ι ≫ K = H.h := by
        rw [hK, Homotopy.cylinder, ← Category.assoc, comp_lift, lift_snd, lift_fst, lift_fst_snd,
          Category.id_comp]
      exact h
    refine ⟨⟨l, SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun w => ?_, hl⟩⟩
    refine PathSimplex.ext ?_ ?_
    · exact (ConcreteCategory.congr_hom (congrArg (NatTrans.app · m) hl) _).trans
        (ConcreteCategory.congr_hom (congrArg (NatTrans.app · m) sq.w) w).symm
    · refine (hl' m _).trans (Eq.trans ?_ (hH' m w))
      refine Eq.trans ?_ (congrArg (SSet.yonedaEquiv.symm w ▷ Δ[1] ≫ ·) hLH)
      refine (congrArg (· ▷ Δ[1] ≫ L.h) (yonedaEquiv_symm_comp w _).symm).trans ?_
      rw [comp_whiskerRight, Category.assoc]
  have : i = Subcomplex.toRange i ≫ (Subcomplex.range i).ι := rfl
  rw [this]
  infer_instance

section Cocones

variable {K : SSet.{u}}

/-- An edge between the apexes of two colimit cocones of one diagram is invertible if a homotopy of
cocones lies over it. -/
theorem isEquivalenceEdge_of_isColimitCylinder {F : K ⟶ X} {k k' : K ⊗ Δ[1] ⟶ X} {z z' : X _⦋0⦌}
    (hk : IsColimitCylinder k z) (hk' : IsColimitCylinder k' z') (L : Homotopy k k') (e : Edge z z')
    (h₀ : ι₀ ▷ Δ[1] ≫ L.h = fst _ _ ≫ F)
    (h₁ : ι₁ ▷ Δ[1] ≫ L.h = snd _ _ ≫ yonedaEquiv.symm e.edge) : IsEquivalenceEdge_o e := by
  obtain ⟨F₁, H₁, rfl, hH₁⟩ := hk
  obtain ⟨F₂, H₂, rfl, hH₂⟩ := hk'
  obtain rfl : F₁ = F := by
    rw [← H₁.h₀, ← L.h₀, ← ι₀_comp_assoc, h₀, ι₀_fst_assoc]
  obtain rfl : F₂ = F₁ := by
    rw [← H₂.h₀, ← L.h₁, ← ι₁_comp_assoc, h₀, ι₁_fst_assoc]
  let s : (coconeSpace_o F₂) _⦋1⦌ :=
    { apex := e.edge
      hom := lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _) ≫ L.h
      hom_zero := h₀
      hom_one := h₁ }
  have hs := isEquivalenceEdge_of_isInitialVertex hH₁ hH₂ (.mk s
    (CoconeSimplex.ext e.src_eq ((congrArg (fun d => (K ◁ d) ▷ Δ[1] ≫ _ ≫ L.h)
      stdSimplex.δ_one_eq_const).trans (congrArg (fst K Δ[0] ▷ Δ[1] ≫ ·) L.h₀)))
    (CoconeSimplex.ext e.tgt_eq ((congrArg (fun d => (K ◁ d) ▷ Δ[1] ≫ _ ≫ L.h)
      stdSimplex.δ_zero_eq_const).trans (congrArg (fst K Δ[0] ▷ Δ[1] ≫ ·) L.h₁))))
  exact hs.map fun I => (I.map (coconeSpace_o.apex F₂)).ofEq rfl

/-- An edge between the apexes of two colimit cocones of one diagram is invertible if triangles
join the cocones over it. -/
theorem isEquivalenceEdge_of_triangle (T : K ⊗ Δ[2] ⟶ X) {z z' : X _⦋0⦌} (e : Edge z z')
    (h₂ : IsColimitCylinder (K ◁ stdSimplex.δ 2 ≫ T) z)
    (h₁ : IsColimitCylinder (K ◁ stdSimplex.δ 1 ≫ T) z')
    (h₀ : K ◁ stdSimplex.δ 0 ≫ T = snd _ _ ≫ yonedaEquiv.symm e.edge) :
    IsEquivalenceEdge_o e := by
  have side {d : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]} {i : Fin 3}
      (h : ∀ k : Fin 2, (stdSimplex.objEquiv (yonedaEquiv (d ≫ squareToTriangle))).toOrderHom k =
        i.succAbove k) : d ≫ squareToTriangle = stdSimplex.δ i :=
    yonedaEquiv.injective (stdSimplex.ext _ _ h)
  have s₂ := side (d := ι₀) (i := 2) fun k => by fin_cases k <;> rfl
  have s₁ := side (d := ι₁) (i := 1) fun k => by fin_cases k <;> rfl
  have s₀ := side (d := lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _)) (i := 0)
    fun k => by fin_cases k <;> rfl
  have s : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ squareToTriangle.{u} =
      const (stdSimplex.obj₀Equiv.symm 0) :=
    yonedaEquiv.injective (stdSimplex.ext _ _ fun k => by fin_cases k <;> rfl)
  exact isEquivalenceEdge_of_isColimitCylinder
    (F := lift (𝟙 K) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ T) h₂ h₁
    (.ofCylinder ((α_ K Δ[1] Δ[1]).hom ≫ K ◁ squareToTriangle ≫ T)
      (congrArg (fun d => K ◁ d ≫ T) s₂) (congrArg (fun d => K ◁ d ≫ T) s₁)) e
    (congrArg (fun d => K ◁ d ≫ T) s) ((congrArg (fun d => K ◁ d ≫ T) s₀).trans h₀)

/-- The edge of a colimit cocone of a diagram on a point is invertible. -/
theorem isEquivalenceEdge_leg_of_isTerminal [Quasicategory X] (hK : IsTerminal K)
    {k : K ⊗ Δ[1] ⟶ X} {z : X _⦋0⦌} (hk : IsColimitCylinder k z) (x : K _⦋0⦌) :
    IsEquivalenceEdge_o (Edge.mk' (leg k x)) := by
  have := isIso_of_isTerminal hK terminalIsTerminal (terminal.from K)
  refine hk.isEquivalenceEdge_leg (.of_isIso _) (fun y => ?_) (fun e => ?_) x
  · let U : SSet.{u} := uliftFunctor.{u, 0}.obj Δ[0]
    have hp : IsIso (hK.from U) := by
      refine ⟨const (ULift.up (stdSimplex.obj₀Equiv.symm 0)), ?_, hK.hom_ext _ _⟩
      ext m s
      refine congrArg ULift.up (stdSimplex.ext _ s.down fun _ => Subsingleton.elim (α := Fin 1) _ _)
    have := isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal (terminal.from Δ[0])
    have h := isColimitCylinder_const_of_isWeakEquivalence (A := Δ[0]) (.of_isIso _) y
    exact (IsColimitCylinder.precomp_iff_rightAnodyne (by simp) (hK.from U)
      (MorphismProperty.of_isIso _ _)).1 (by simpa using h)
  · have he : K.σ 0 (K.δ 0 e) = e := yonedaEquiv.symm.injective (hK.hom_ext _ _)
    exact isEquivalenceEdge_of_edge_eq (e := Edge.mk' (X.σ 0 _))
      ((σ_naturality_apply (ι₀ ≫ k) 0 (K.δ 0 e)).symm.trans (congrArg _ he))
      (isEquivalenceEdge_σ _)

end Cocones

end SatakeTheory.QuasicategoryFacts
