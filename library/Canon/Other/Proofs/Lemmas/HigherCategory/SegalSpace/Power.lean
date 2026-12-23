import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Exponential
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.InnerAnodyne
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

/-!
# Powers of Segal spaces by simplicial sets

The exponential of a simplicial space by a discrete one is its power by a simplicial set. Powers
of discretely fibrant Segal spaces are again such. For a complete one the space of squares with
invertible sides is that of edges, so the power by the interval is complete, and restriction along
the first vertex of the walking chain stays a trivial fibration after multiplying by any simplex.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)
open SSet.modelCategoryQuillen

universe u

namespace Canon

/-- Unions of components include by Kan fibrations. -/
theorem fibration_componentsSubcomplex_ι (Z : SSet.{u}) (S : Set (SSet.π₀ Z)) :
    Fibration (componentsSubcomplex Z S).ι := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B i hi
  simp only [J, MorphismProperty.iSup_iff] at hi
  obtain ⟨m, ⟨j⟩⟩ := hi
  refine ⟨fun {u v} w ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_ne j
  let a : (Λ[m + 1, j] : SSet.{u}) _⦋0⦌ :=
    (SSet.horn.ι j k hk).app _ (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin (m + 1)))
  have hv : ∀ x, SSet.π₀.mk (v.app (op ⦋0⦌) x) ∈ S := fun x ↦ by
    have key : ∀ x y : (Δ[m + 1] : SSet.{u}) _⦋0⦌,
        SSet.π₀.mk (v.app _ x) = SSet.π₀.mk (v.app _ y) := fun x y ↦ by
      have e : ∀ x : (Δ[m + 1] : SSet.{u}) _⦋0⦌, x = (Δ[m + 1] : SSet.{u}).map
          (SSet.stdSimplex.objEquiv x).op (SSet.stdSimplex.objEquiv.symm (𝟙 _)) := fun x ↦
        SSet.stdSimplex.objEquiv.injective (Category.comp_id (SSet.stdSimplex.objEquiv x)).symm
      rw [e x, e y, NatTrans.naturality_apply, NatTrans.naturality_apply, π₀_mk_vertex,
        π₀_mk_vertex]
    rw [key x ((Λ[m + 1, j].ι).app _ a)]
    have := π₀_mk_mem_of_componentsSubcomplex S (u.app _ a)
    rwa [show (componentsSubcomplex Z S).ι.app _ (u.app _ a) = v.app _ (Λ[m + 1, j].ι.app _ a) from
      ConcreteCategory.congr_hom (NatTrans.congr_app w.w _) a] at this
  refine CommSq.HasLift.mk' ⟨componentsLift S v hv, ?_, componentsLift_ι _ _ _⟩
  rw [← cancel_mono (componentsSubcomplex Z S).ι, Category.assoc, componentsLift_ι, w.w]

namespace mapSpace

variable {J : Type} [SmallCategory J] {X X' : J ⥤ SSet.{u}}

/-- Isomorphic diagrams have isomorphic mapping spaces. -/
@[simps]
noncomputable def isoOfIso (e : X ≅ X') (Y : J ⥤ SSet.{u}) :
    mapSpace X Y ≅ mapSpace X' Y where
  hom := precomp e.inv Y
  inv := precomp e.hom Y
  hom_inv_id := by rw [← precomp_comp, Iso.hom_inv_id, precomp_id]
  inv_hom_id := by rw [← precomp_comp, Iso.inv_hom_id, precomp_id]

end mapSpace

namespace SimplicialSpace

variable {X Y : SimplicialSpace.{u}} {P K L : SSet.{u}}

/-- Maps of simplicial spaces preserve invertibility of edges. -/
theorem IsInvertibleEdge.map (F : X ⟶ Y) {f : (X _⦋1⦌) _⦋0⦌} (h : X.IsInvertibleEdge f) :
    Y.IsInvertibleEdge ((F.app _).app _ f) := by
  have key : ∀ {a b : SimplexCategory} (φ : a ⟶ b) (s : (X.obj (op b)) _⦋0⦌),
      (Y.map φ.op).app _ ((F.app _).app _ s) = (F.app _).app _ ((X.map φ.op).app _ s) :=
    fun φ s ↦ (ConcreteCategory.congr_hom (NatTrans.congr_app (F.naturality φ.op) _) s).symm
  have keep : ∀ {a : SimplexCategoryᵒᵖ} {x y : (X.obj a) _⦋0⦌},
      SSet.π₀.mk x = SSet.π₀.mk y →
        SSet.π₀.mk ((F.app a).app _ x) = SSet.π₀.mk ((F.app a).app _ y) := fun {a x y} e ↦ by
    have := congrArg (SSet.mapπ₀ (F.app a)) e
    rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at this
  obtain ⟨⟨s, z, hs, hz⟩, t, y, ht, hy⟩ := h
  refine ⟨⟨(F.app _).app _ s, (F.app _).app _ z, ?_, ?_⟩,
    (F.app _).app _ t, (F.app _).app _ y, ?_, ?_⟩ <;>
  · simp only [SimplicialObject.δ_def, SimplicialObject.σ_def, key]
    first
      | exact keep hs
      | exact keep hz
      | exact keep ht
      | exact keep hy

/-- A product of discrete simplicial spaces is discrete. -/
def discreteTensorIso (P K : SSet.{u}) :
    discreteSpace P ⊗ discreteSpace K ≅ discreteSpace (P ⊗ K) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl

/-- The power of a simplicial space by a simplicial set. -/
noncomputable abbrev power (P : SSet.{u}) (X : SimplicialSpace.{u}) : SimplicialSpace.{u} :=
  diagramExp (discreteSpace P) X

/-- Maps out of a discrete simplicial space into a power are those out of the product. -/
noncomputable def powerIso (P K : SSet.{u}) (X : SimplicialSpace.{u}) :
    mapSpace (discreteSpace K) (X.power P) ≅ mapSpace (discreteSpace (P ⊗ K)) X :=
  mapSpace.diagramExpIso _ _ X ≪≫ mapSpace.isoOfIso (discreteTensorIso P K) X

/-- The correspondence respects restriction. -/
theorem powerIso_precomp (c : K ⟶ L) (P : SSet.{u}) (X : SimplicialSpace.{u}) :
    mapSpace.precomp (discreteSpaceMap c) (X.power P) ≫ (powerIso P K X).hom =
      (powerIso P L X).hom ≫ mapSpace.precomp (discreteSpaceMap (P ◁ c)) X := by
  rw [powerIso, powerIso, Iso.trans_hom, Iso.trans_hom, reassoc_of% mapSpace.diagramExpIso_precomp,
    Category.assoc, mapSpace.isoOfIso_hom, mapSpace.isoOfIso_hom, ← mapSpace.precomp_comp,
    ← mapSpace.precomp_comp]
  refine congrArg (fun φ ↦ _ ≫ mapSpace.precomp φ X) ?_
  exact NatTrans.ext (funext fun _ ↦ rfl)

/-- Restriction into a power is restriction along the product. -/
noncomputable def powerArrowIso (c : K ⟶ L) (P : SSet.{u}) (X : SimplicialSpace.{u}) :
    Arrow.mk (mapSpace.precomp (discreteSpaceMap c) (X.power P)) ≅
      Arrow.mk (mapSpace.precomp (discreteSpaceMap (P ◁ c)) X) :=
  Arrow.isoMk (powerIso P L X) (powerIso P K X) (powerIso_precomp c P X).symm

/-- Restriction into a power is a trivial fibration exactly when restriction along the product
is one. -/
theorem restrictionEquivalences_power_iff (c : K ⟶ L) :
    (X.power P).restrictionEquivalences c ↔ X.restrictionEquivalences (P ◁ c) :=
  (MorphismProperty.monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff (powerArrowIso c P X)

/-- A power of a discretely fibrant simplicial space is discretely fibrant. -/
theorem IsDiscretelyFibrant.power (hF : X.IsDiscretelyFibrant) (P : SSet.{u}) :
    (X.power P).IsDiscretelyFibrant := by
  intro K L c hc
  have := hc
  have : Mono (P ◁ c) := ⟨fun g h w ↦ CartesianMonoidalCategory.hom_ext _ _
    (by simpa using w =≫ fst _ _) ((cancel_mono c).1 (by simpa using w =≫ snd _ _))⟩
  have h := hF (P ◁ c) inferInstance
  rw [SSet.modelCategoryQuillen.fibration_iff] at h ⊢
  exact (J.rlp.arrow_mk_iso_iff (powerArrowIso c P X)).2 h

/-- The levels of a power of a discretely fibrant simplicial space are Kan complexes. -/
theorem IsDiscretelyFibrant.kanComplex_power (hF : X.IsDiscretelyFibrant) (P : SSet.{u})
    (a : SimplexCategoryᵒᵖ) : SSet.KanComplex ((X.power P).obj a) := by
  have := (hF.power P).kanComplex_mapSpace (SSet.stdSimplex.obj a.unop)
  exact isFibrant_of_fibration (evalStd a.unop (X.power P)).inv

/-- A power of a discretely fibrant Segal space is a Segal space. -/
theorem IsDiscretelyFibrant.isSegalSpace_power (hF : X.IsDiscretelyFibrant) (hX : X.IsSegalSpace)
    (P : SSet.{u}) : (X.power P).IsSegalSpace := by
  refine ⟨hF.kanComplex_power P, fun m l ↦ ?_⟩
  obtain ⟨e⟩ := nonempty_arrowIso_spineMap (X.power P) m l
  refine ((hF.power P).isHomotopyPullback_iff (hF.kanComplex_power P) m l).2
    ((MorphismProperty.rlp _).arrow_mk_iso_iff e |>.1 ?_)
  exact (restrictionEquivalences_power_iff _).2 (restrictionEquivalences_of_innerAnodyne hF hX
    ((SSet.innerAnodyneExtensions.whiskerLeft (innerAnodyne_spine m l)) P))

/-- A point of the power as a section of the second projection. -/
noncomputable abbrev sectionAt (p : (Δ[0] : SSet.{u}) ⟶ P) (a : SimplexCategory) :
    SSet.stdSimplex.{u}.obj a ⟶ P ⊗ SSet.stdSimplex.{u}.obj a :=
  lift (SSet.stdSimplex.isTerminalObj₀.from _ ≫ p) (𝟙 _)

/-- Evaluation of a power at a point, on one level. -/
noncomputable def powerEvalApp (p : (Δ[0] : SSet.{u}) ⟶ P) (X : SimplicialSpace.{u})
    (a : SimplexCategory) : (X.power P).obj (op a) ⟶ X.obj (op a) :=
  (evalStd a (X.power P)).inv ≫ (powerIso P _ X).hom ≫
    mapSpace.precomp (discreteSpaceMap (sectionAt p a)) X ≫ (evalStd a X).hom

/-- Evaluation of a power at a point. -/
noncomputable def powerEval (p : (Δ[0] : SSet.{u}) ⟶ P) (X : SimplicialSpace.{u}) :
    X.power P ⟶ X where
  app a := powerEvalApp p X a.unop
  naturality := by
    rintro ⟨b⟩ ⟨a⟩ f
    obtain ⟨f, rfl⟩ : ∃ g : a ⟶ b, f = g.op := ⟨f.unop, rfl⟩
    change (X.power P).map f.op ≫ powerEvalApp p X a = powerEvalApp p X b ≫ X.map f.op
    rw [← cancel_epi (evalStd b (X.power P)).hom, powerEvalApp, powerEvalApp,
      ← reassoc_of% evalStd_naturality, Iso.hom_inv_id_assoc, reassoc_of% powerIso_precomp,
      Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, ← evalStd_naturality,
      ← reassoc_of% mapSpace.precomp_comp, ← reassoc_of% mapSpace.precomp_comp,
      ← Functor.whiskerRight_comp, ← Functor.whiskerRight_comp]
    congr 4

/-- Evaluation at a point is a weak equivalence on one level exactly when restriction along the
product of the simplex with the point is a trivial fibration. -/
theorem IsDiscretelyFibrant.isWeakEquivalence_powerEval_app_iff (hF : X.IsDiscretelyFibrant)
    (p : (Δ[0] : SSet.{u}) ⟶ P) (a : SimplexCategory) :
    IsWeakEquivalence ((powerEval p X).app (op a)) ↔
      X.restrictionEquivalences (SSet.stdSimplex.{u}.obj a ◁ p) := by
  let i : SSet.stdSimplex.{u}.obj a ⊗ Δ[0] ≅ SSet.stdSimplex.{u}.obj a :=
    { hom := fst _ _
      inv := lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _)
      hom_inv_id := CartesianMonoidalCategory.hom_ext _ _ (by simp)
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) }
  have : Mono (sectionAt p a) := mono_of_mono_fac (CartesianMonoidalCategory.lift_snd _ _)
  have hT : fst (SSet.stdSimplex.{u}.obj a) (Δ[0] : SSet.{u}) ≫
      SSet.stdSimplex.isTerminalObj₀.from _ = snd _ _ :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have e : i.hom ≫ sectionAt p a = SSet.stdSimplex.{u}.obj a ◁ p ≫ (β_ _ _).hom :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp [i, reassoc_of% hT]) (by simp [i])
  rw [restrictionEquivalences_iff_of_arrowIso (c' := sectionAt p a) (Arrow.isoMk i (β_ _ _) e),
    hF.restrictionEquivalences_iff]
  exact (IsWeakEquivalence.comp_iff_right (IsWeakEquivalence.of_isIso _)).trans
    ((IsWeakEquivalence.comp_iff_right (IsWeakEquivalence.of_isIso _)).trans
      (IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_isIso _)))

/-- The two triangles of the square glue along its diagonal. -/
theorem isPushout_squareTriangles :
    IsPushout (SSet.stdSimplex.{u}.map (SimplexCategory.δ (1 : Fin 3)))
      (SSet.stdSimplex.{u}.map (SimplexCategory.δ (1 : Fin 3)))
      (lift (SSet.stdSimplex.{u}.map (SimplexCategory.σ (0 : Fin 2)))
        (SSet.stdSimplex.{u}.map (SimplexCategory.σ (1 : Fin 2))))
      (lift (SSet.stdSimplex.{u}.map (SimplexCategory.σ (1 : Fin 2)))
        (SSet.stdSimplex.{u}.map (SimplexCategory.σ (0 : Fin 2)))) := by
  refine IsPushout.of_forall_isPushout_app fun ⟨d⟩ ↦ ?_
  induction d using SimplexCategory.rec with | _ d
  have dec₁ : ∀ x y : Fin 3, (0 : Fin 2).predAbove x = (1 : Fin 2).predAbove y →
      (1 : Fin 2).predAbove x = (0 : Fin 2).predAbove y →
      x = (1 : Fin 3).succAbove ((0 : Fin 2).predAbove x) ∧
        y = (1 : Fin 3).succAbove ((0 : Fin 2).predAbove x) := by decide
  have dec₂ : ∀ x y : Fin 3, (0 : Fin 2).predAbove x = (0 : Fin 2).predAbove y →
      (1 : Fin 2).predAbove x = (1 : Fin 2).predAbove y → x = y := by decide
  have dec₃ : ∀ z : Fin 2, (0 : Fin 2).predAbove ((1 : Fin 3).succAbove z) =
      (1 : Fin 2).predAbove ((1 : Fin 3).succAbove z) := by decide
  have dec₄ : ∀ p q : Fin 2, p ≤ q → ∃ v : Fin 3, (v : ℕ) = p.val + q.val ∧
      (0 : Fin 2).predAbove v = p ∧ (1 : Fin 2).predAbove v = q := by decide
  have dec₅ : ∀ p q p' q' : Fin 2, p' ≤ p → q' ≤ q → q' < p' → p < q → False := by decide
  have dec₆ : ∀ p q p' q' : Fin 2, p ≤ p' → q ≤ q' → q' < p' → p < q → False := by decide
  have coords : ∀ {a b a' b' : Fin 2} {x y : (Δ[2] : SSet.{u}) _⦋d⦌},
      (lift (SSet.stdSimplex.{u}.map (SimplexCategory.σ a))
          (SSet.stdSimplex.{u}.map (SimplexCategory.σ b))).app _ x =
        (lift (SSet.stdSimplex.{u}.map (SimplexCategory.σ a'))
          (SSet.stdSimplex.{u}.map (SimplexCategory.σ b'))).app _ y →
      ∀ k, a.predAbove (x k) = a'.predAbove (y k) ∧ b.predAbove (x k) = b'.predAbove (y k) := by
    intro a b a' b' x y h k
    have h₀ : (SSet.stdSimplex.{u}.map (SimplexCategory.σ a)).app _ x =
        (SSet.stdSimplex.{u}.map (SimplexCategory.σ a')).app _ y := congrArg Prod.fst h
    have h₁ : (SSet.stdSimplex.{u}.map (SimplexCategory.σ b)).app _ x =
        (SSet.stdSimplex.{u}.map (SimplexCategory.σ b')).app _ y := congrArg Prod.snd h
    exact ⟨congrArg (fun t : (Δ[1] : SSet.{u}) _⦋d⦌ ↦ t k) h₀,
      congrArg (fun t : (Δ[1] : SSet.{u}) _⦋d⦌ ↦ t k) h₁⟩
  have monoApp : Mono ((lift (SSet.stdSimplex.{u}.map (SimplexCategory.σ (0 : Fin 2)))
      (SSet.stdSimplex.{u}.map (SimplexCategory.σ (1 : Fin 2)))).app (op ⦋d⦌)) :=
    (mono_iff_injective _).2 fun x y h ↦ SSet.stdSimplex.ext _ _ fun k ↦ by
      obtain ⟨h₀, h₁⟩ := coords h k
      exact dec₂ _ _ h₀ h₁
  refine Types.isPushout_of_isPullback_of_mono' ?_ ?_ ?_
  · refine (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
    · ext z
      refine Prod.ext (SSet.stdSimplex.ext _ _ fun k ↦ ?_) (SSet.stdSimplex.ext _ _ fun k ↦ ?_)
      · exact dec₃ _
      · exact (dec₃ _).symm
    · rintro x y ⟨h, -⟩
      exact SSet.stdSimplex.ext _ _ fun k ↦ Fin.succAbove_right_injective
        (congrArg (fun t : (Δ[2] : SSet.{u}) _⦋d⦌ ↦ t k) h)
    · intro x y h
      refine ⟨(SSet.stdSimplex.{u}.map (SimplexCategory.σ (0 : Fin 2))).app _ x, ?_, ?_⟩ <;>
        refine SSet.stdSimplex.ext _ _ fun k ↦ ?_
      · exact ((dec₁ _ _ (coords h k).1 (coords h k).2).1).symm
      · exact ((dec₁ _ _ (coords h k).1 (coords h k).2).2).symm
  · refine Set.eq_univ_of_forall fun t ↦ ?_
    have build : ∀ (p q : Fin (d + 1) →o Fin 2), (∀ k, p k ≤ q k) →
        ∃ v : (Δ[2] : SSet.{u}) _⦋d⦌, ∀ k, (0 : Fin 2).predAbove (v k) = p k ∧
          (1 : Fin 2).predAbove (v k) = q k := fun p q hpq ↦ by
      choose v hv hv₀ hv₁ using fun k ↦ dec₄ (p k) (q k) (hpq k)
      refine ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨v, fun a b hab ↦
        Fin.le_def.2 ?_⟩), fun k ↦ ⟨hv₀ k, hv₁ k⟩⟩
      have := Fin.le_def.1 (p.monotone hab)
      have := Fin.le_def.1 (q.monotone hab)
      rw [hv, hv]
      omega
    let p := SSet.stdSimplex.asOrderHom t.1
    let q := SSet.stdSimplex.asOrderHom t.2
    by_cases h : ∀ k, p k ≤ q k
    · obtain ⟨v, hv⟩ := build p q h
      exact Or.inl ⟨v, Prod.ext (SSet.stdSimplex.ext _ _ fun k ↦ (hv k).1)
        (SSet.stdSimplex.ext _ _ fun k ↦ (hv k).2)⟩
    · push Not at h
      obtain ⟨k₀, hk₀⟩ := h
      obtain ⟨v, hv⟩ := build q p fun k ↦ not_lt.1 fun hk ↦ by
        rcases le_total k k₀ with e | e
        · exact dec₆ _ _ _ _ (p.monotone e) (q.monotone e) hk₀ hk
        · exact dec₅ _ _ _ _ (p.monotone e) (q.monotone e) hk₀ hk
      exact Or.inr ⟨v, Prod.ext (SSet.stdSimplex.ext _ _ fun k ↦ (hv k).2)
        (SSet.stdSimplex.ext _ _ fun k ↦ (hv k).1)⟩
  · intro x y _ _ h
    exact SSet.stdSimplex.ext _ _ fun k ↦ dec₂ _ _ (coords h k).2 (coords h k).1

/-- The interval as the product with a point. -/
noncomputable def intervalTensorIso : (Δ[1] : SSet.{u}) ≅ Δ[1] ⊗ Δ[0] where
  hom := lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _)
  inv := fst _ _
  inv_hom_id := CartesianMonoidalCategory.hom_ext _ _ (by simp)
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

namespace IsDiscretelyFibrant

variable (hF : X.IsDiscretelyFibrant) (hX : X.IsCompleteSegalSpace)

include hF hX

/-- In a complete Segal space a triangle with invertible first or second edge is determined up to
homotopy by its long edge. -/
theorem isWeakEquivalence_longEdge :
    IsWeakEquivalence (pullback.fst (X.face₂ 2) X.invertibleEdges.ι ≫ X.face₂ 1) ∧
      IsWeakEquivalence (pullback.fst (X.face₂ 0) X.invertibleEdges.ι ≫ X.face₂ 1) := by
  have hS := hF.isStrictSegal hX.toIsSegalSpace
  have := hS.kanComplex
  have : Fibration (X.face₁ 0) := hF.fibration_map (SimplexCategory.δ (0 : Fin 2))
  have : Fibration (X.face₁ 1) := hF.fibration_map (SimplexCategory.δ (1 : Fin 2))
  have := fibration_componentsSubcomplex_ι (X _⦋1⦌)
    {c | ∃ f, SSet.π₀.mk f = c ∧ X.IsInvertibleEdge f}
  have : Fibration X.invertibleEdges.ι := this
  have : SSet.KanComplex (X.invertibleEdges : SSet) := isFibrant_of_fibration X.invertibleEdges.ι
  let ι := X.invertibleEdges.ι
  have hι : X.toInvertibleEdges ≫ ι = X.deg₀ := SSet.Subcomplex.lift_ι _ _
  have he : ∀ i : Fin 2, IsWeakEquivalence (ι ≫ X.face₁ i) := fun i ↦ by
    refine (IsWeakEquivalence.comp_iff_right hX.complete).1 ?_
    rw [reassoc_of% hι]
    fin_cases i
    · exact σ_δ_zero.symm ▸ IsWeakEquivalence.id _
    · exact σ_δ_one.symm ▸ IsWeakEquivalence.id _
  constructor
  · -- the other edge determines the triangle
    let κ : pullback (X.face₂ 2) ι ⟶ pullback (ι ≫ X.face₁ 0) (X.face₁ 1) :=
      pullback.lift (pullback.snd _ _) (pullback.fst _ _ ≫ X.face₂ 0)
        (by rw [← pullback.condition_assoc, δ_two_δ_zero, Category.assoc])
    let π : pullback (ι ≫ X.face₁ 0) (X.face₁ 1) ⟶ pullback (X.face₁ 0) (X.face₁ 1) :=
      pullback.map _ _ _ _ ι (𝟙 _) (𝟙 _) (by simp [ι]) (by simp)
    have pbπ : IsPullback π (pullback.fst _ _) (pullback.fst _ _) ι := by
      refine IsPullback.of_right (h₁₂ := pullback.snd _ _) (h₂₂ := X.face₁ 0) ?_
        (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback (X.face₁ 0) (X.face₁ 1)).flip
      rw [pullback.lift_snd, Category.comp_id]
      exact (IsPullback.of_hasPullback (ι ≫ X.face₁ 0) (X.face₁ 1)).flip
    have pbκ : IsPullback (pullback.fst _ _) κ
        (pullback.lift (X.face₂ 2) (X.face₂ 0) δ_two_δ_zero) π := by
      refine IsPullback.of_bot ?_ ?_ pbπ
      · rw [pullback.lift_fst, pullback.lift_fst]
        exact IsPullback.of_hasPullback (X.face₂ 2) ι
      · refine pullback.hom_ext ?_ ?_
        · simp only [κ, π, pullback.map, Category.assoc, pullback.lift_fst,
            pullback.lift_fst_assoc]
          exact pullback.condition
        · simp only [κ, π, pullback.map, Category.assoc, pullback.lift_snd,
            Category.comp_id]
    have hκ : IsWeakEquivalence κ :=
      .of_rlp (MorphismProperty.of_isPullback pbκ hS.triangle)
    have hsnd : IsWeakEquivalence (pullback.snd (ι ≫ X.face₁ 0) (X.face₁ 1)) :=
      IsWeakEquivalence.of_isPullback (he 0) (IsPullback.of_hasPullback _ _).flip
    have h₀ : IsWeakEquivalence (pullback.fst (X.face₂ 2) ι ≫ X.face₂ 0) := by
      have := hκ.comp hsnd
      rwa [pullback.lift_snd] at this
    let s : X _⦋1⦌ ⟶ pullback (X.face₂ 2) ι :=
      pullback.lift (X.deg₁ 0) (X.face₁ 1 ≫ X.toInvertibleEdges) (by
        rw [Category.assoc, hι]
        exact X.δ_comp_σ_of_gt (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide))
    have hs : IsWeakEquivalence s := (IsWeakEquivalence.comp_iff_left h₀).1 (by
      rw [pullback.lift_fst_assoc, show X.deg₁ 0 ≫ X.face₂ 0 = 𝟙 _ from
        X.δ_comp_σ_self (i := (0 : Fin 2))]
      exact IsWeakEquivalence.id _)
    exact (IsWeakEquivalence.comp_iff_right hs).1 (by
      rw [pullback.lift_fst_assoc, show X.deg₁ 0 ≫ X.face₂ 1 = 𝟙 _ from
        X.δ_comp_σ_succ (i := (0 : Fin 2))]
      exact IsWeakEquivalence.id _)
  · let κ : pullback (X.face₂ 0) ι ⟶ pullback (X.face₁ 0) (ι ≫ X.face₁ 1) :=
      pullback.lift (pullback.fst _ _ ≫ X.face₂ 2) (pullback.snd _ _)
        (by rw [← pullback.condition_assoc, ← δ_two_δ_zero, Category.assoc])
    let π : pullback (X.face₁ 0) (ι ≫ X.face₁ 1) ⟶ pullback (X.face₁ 0) (X.face₁ 1) :=
      pullback.map _ _ _ _ (𝟙 _) ι (𝟙 _) (by simp) (by simp [ι])
    have pbπ : IsPullback π (pullback.snd _ _) (pullback.snd _ _) ι := by
      refine IsPullback.of_right (h₁₂ := pullback.fst _ _) (h₂₂ := X.face₁ 1) ?_
        (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback (X.face₁ 0) (X.face₁ 1))
      rw [pullback.lift_fst, Category.comp_id]
      exact IsPullback.of_hasPullback (X.face₁ 0) (ι ≫ X.face₁ 1)
    have pbκ : IsPullback (pullback.fst _ _) κ
        (pullback.lift (X.face₂ 2) (X.face₂ 0) δ_two_δ_zero) π := by
      refine IsPullback.of_bot ?_ ?_ pbπ
      · rw [pullback.lift_snd, pullback.lift_snd]
        exact IsPullback.of_hasPullback (X.face₂ 0) ι
      · refine pullback.hom_ext ?_ ?_
        · simp only [κ, π, pullback.map, Category.assoc, pullback.lift_fst,
            Category.comp_id]
        · simp only [κ, π, pullback.map, Category.assoc, pullback.lift_snd,
            pullback.lift_snd_assoc]
          exact pullback.condition
    have hκ : IsWeakEquivalence κ :=
      .of_rlp (MorphismProperty.of_isPullback pbκ hS.triangle)
    have hfst : IsWeakEquivalence (pullback.fst (X.face₁ 0) (ι ≫ X.face₁ 1)) :=
      IsWeakEquivalence.of_isPullback (he 1) (IsPullback.of_hasPullback _ _)
    have h₂ : IsWeakEquivalence (pullback.fst (X.face₂ 0) ι ≫ X.face₂ 2) := by
      have := hκ.comp hfst
      rwa [pullback.lift_fst] at this
    let s : X _⦋1⦌ ⟶ pullback (X.face₂ 0) ι :=
      pullback.lift (X.deg₁ 1) (X.face₁ 0 ≫ X.toInvertibleEdges) (by
        rw [Category.assoc, hι]
        exact X.δ_comp_σ_of_le (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl)
    have hs : IsWeakEquivalence s := (IsWeakEquivalence.comp_iff_left h₂).1 (by
      rw [pullback.lift_fst_assoc, show X.deg₁ 1 ≫ X.face₂ 2 = 𝟙 _ from
        X.δ_comp_σ_succ (i := (1 : Fin 2))]
      exact IsWeakEquivalence.id _)
    exact (IsWeakEquivalence.comp_iff_right hs).1 (by
      rw [pullback.lift_fst_assoc, show X.deg₁ 1 ≫ X.face₂ 1 = 𝟙 _ from
        X.δ_comp_σ_self (i := (1 : Fin 2))]
      exact IsWeakEquivalence.id _)

end IsDiscretelyFibrant

end SimplicialSpace

end Canon
