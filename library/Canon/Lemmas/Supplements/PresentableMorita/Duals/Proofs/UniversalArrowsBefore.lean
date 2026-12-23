import Canon.Lemmas.InfinityCat.AdjointLifting.Proofs.OppositeSquares
import Canon.Lemmas.Supplements.PresentableMorita.Duals.OppositeFamily
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.AdjointArrows
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.UniversalArrows
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.UniversalCounit
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Whiskerings

/-!
# Left adjoints of the opposite

Composition of the arrows before an arrow with it becomes composition with the arrows after it, if
arrows and 2-morphisms are reversed.  So an arrow has a right adjoint exactly when its opposite has
one, and what is known about the arrows after a left adjoint also holds for those before it.

## Main results

* `Supplements.hasRightAdjointArrow_opSimplex_iff`
* `Supplements.HasRightAdjointArrow.exists_isUniversalArrow_before`
* `Supplements.HasRightAdjointArrow.isUniversalArrow_of_isWhiskeringBefore`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite InfinityCat
open SimplexCategory (rev const)

noncomputable section

namespace Supplements

variable {Φ : SimplicialObject SSet.{u}}

/-- A simplex, as one of the opposite. -/
abbrev opSimplex {k m : ℕ} (x : Φ _⦋k⦌ _⦋m⦌) : (oppositeFamily Φ) _⦋k⦌ _⦋m⦌ :=
  SSet.opObjEquiv.symm x

/-- The faces of a simplex of the opposite. -/
theorem δ_opSimplex {k m : ℕ} (i : Fin (k + 2)) (x : Φ _⦋k + 1⦌ _⦋m⦌) :
    ((oppositeFamily Φ).δ i).app _ (opSimplex x) = opSimplex ((Φ.δ i.rev).app _ x) :=
  congrArg (fun f => f.app _ (opSimplex x)) (oppositeFamily_δ i)

/-- The identities of the opposite. -/
theorem σ_opSimplex {m : ℕ} (x : Φ _⦋0⦌ _⦋m⦌) :
    ((oppositeFamily Φ).σ 0).app _ (opSimplex x) = opSimplex ((Φ.σ 0).app _ x) :=
  congrArg (fun θ => opSimplex ((Φ.map (Quiver.Hom.op θ)).app _ x))
    (SimplexCategory.rev_map_σ (0 : Fin 1))

/-- The fibre of the opposite of two maps. -/
theorem fibre_lift_op {X S T : SSet.{u}} (a : X ⟶ S) (b : X ⟶ T) (s : S _⦋0⦌) (t : T _⦋0⦌) :
    fibre (lift (SSet.opFunctor.map b) (SSet.opFunctor.map a))
      ((SSet.opObjEquiv.symm t, SSet.opObjEquiv.symm s) :
        (SSet.opFunctor.obj T ⊗ SSet.opFunctor.obj S : SSet.{u}) _⦋0⦌) =
      (fibre (lift a b) ((s, t) : (S ⊗ T : SSet.{u}) _⦋0⦌)).op := by
  ext n x
  constructor
  · intro hx
    obtain ⟨g, hg⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 hx
    exact (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2
      ⟨rev.map g, Prod.ext (congrArg Prod.snd hg) (congrArg Prod.fst hg)⟩
  · intro hx
    obtain ⟨g, hg⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 hx
    have hg' : rev.map (rev.map g) = g := SimplexCategory.rev_map_rev_map g
    refine (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨rev.map g, Prod.ext ?_ ?_⟩
    · exact (congrArg (fun g => T.map (Quiver.Hom.op g) t) hg').trans (congrArg Prod.snd hg)
    · exact (congrArg (fun g => S.map (Quiver.Hom.op g) s) hg').trans (congrArg Prod.fst hg)

/-- The arrows of the opposite. -/
theorem arrowsBetween_opSimplex (a b : Φ _⦋0⦌ _⦋0⦌) :
    arrowsBetween (oppositeFamily Φ) (opSimplex b) (opSimplex a) = (arrowsBetween Φ a b).op :=
  (congrArg₂ (fun p q => fibre (lift p q) ((SSet.opObjEquiv.symm b, SSet.opObjEquiv.symm a) :
    (SSet.opFunctor.obj (Φ _⦋0⦌) ⊗ SSet.opFunctor.obj (Φ _⦋0⦌) : SSet.{u}) _⦋0⦌))
    (oppositeFamily_δ 1) (oppositeFamily_δ 0)).trans (fibre_lift_op (Φ.δ 1) (Φ.δ 0) a b)

/-- The triangles after an opposite arrow. -/
theorem trianglesAfter_opSimplex (a : Φ _⦋0⦌ _⦋0⦌) (f : Φ _⦋1⦌ _⦋0⦌) :
    trianglesAfter (oppositeFamily Φ) (opSimplex f) (opSimplex a) = (trianglesBefore Φ a f).op :=
  (congrArg₂ (fun p q => fibre (lift p q) ((SSet.opObjEquiv.symm f, SSet.opObjEquiv.symm a) :
    (SSet.opFunctor.obj (Φ _⦋1⦌) ⊗ SSet.opFunctor.obj (Φ _⦋0⦌) : SSet.{u}) _⦋0⦌))
    (oppositeFamily_δ 2) (congrArg (fun θ => SSet.opFunctor.map (Φ.map (Quiver.Hom.op θ)))
      (rev_map_const 2).2)).trans
    (fibre_lift_op (Φ.map (const ⦋0⦌ ⦋2⦌ 0).op) (Φ.δ 0) a f)

/-- Equal subcomplexes of the opposite are isomorphic. -/
theorem exists_iso_op {X : SSet.{u}} {S : X.Subcomplex} {T : (SSet.opFunctor.obj X).Subcomplex}
    (h : T = S.op) : ∃ j : (T : SSet.{u}) ≅ SSet.opFunctor.obj (S : SSet.{u}),
      j.hom ≫ SSet.opFunctor.map S.ι = T.ι := by
  subst h
  exact ⟨Iso.refl _, rfl⟩

/-- Simplices that correspond to each other are equal. -/
theorem val_eq_of_iso_op {X : SSet.{u}} {S : X.Subcomplex} {T : (SSet.opFunctor.obj X).Subcomplex}
    {j : (T : SSet.{u}) ≅ SSet.opFunctor.obj (S : SSet.{u})}
    (hj : j.hom ≫ SSet.opFunctor.map S.ι = T.ι) {m : SimplexCategoryᵒᵖ} {y : (T : SSet.{u}).obj m}
    {s : (S : SSet.{u}).obj m} (h : SSet.opObjEquiv.symm s = j.hom.app m y) :
    y.1 = SSet.opObjEquiv.symm s.1 :=
  have h₁ : T.ι.app m y = (SSet.opFunctor.map S.ι).app m (j.hom.app m y) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hj m) y).symm
  h₁.trans (congrArg ((SSet.opFunctor.map S.ι).app m) h.symm)

/-- **Composition with an opposite arrow** is composition of the arrows before it. -/
theorem exists_iso_composeAfter_op (a : Φ _⦋0⦌ _⦋0⦌) (f : Φ _⦋1⦌ _⦋0⦌) :
    ∃ (j : (trianglesAfter (oppositeFamily Φ) (opSimplex f) (opSimplex a) : SSet.{u}) ≅
        SSet.opFunctor.obj (trianglesBefore Φ a f : SSet.{u}))
      (k : (arrowsBetween (oppositeFamily Φ) (((oppositeFamily Φ).δ 1).app _ (opSimplex f))
        (opSimplex a) : SSet.{u}) ≅
          SSet.opFunctor.obj (arrowsBetween Φ a ((Φ.δ 0).app _ f) : SSet.{u})),
      composeAfter (oppositeFamily Φ) (opSimplex f) (opSimplex a) ≫ k.hom =
        j.hom ≫ SSet.opFunctor.map (composeBefore Φ a f) ∧
      j.hom ≫ SSet.opFunctor.map (trianglesBefore Φ a f).ι = (trianglesAfter _ _ _).ι ∧
      k.hom ≫ SSet.opFunctor.map (arrowsBetween Φ a ((Φ.δ 0).app _ f)).ι =
        (arrowsBetween _ _ _).ι := by
  have : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  obtain ⟨j, hj⟩ := exists_iso_op (trianglesAfter_opSimplex a f)
  obtain ⟨k, hk⟩ := exists_iso_op ((congrArg (fun b => arrowsBetween (oppositeFamily Φ) b
    (opSimplex a)) (δ_opSimplex 1 f)).trans (arrowsBetween_opSimplex a ((Φ.δ 0).app _ f)))
  refine ⟨j, k, ?_, hj, hk⟩
  rw [← cancel_mono (SSet.opFunctor.map (arrowsBetween Φ a ((Φ.δ 0).app _ f)).ι)]
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hk).trans ?_)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (j.hom ≫ ·) (SSet.opFunctor.map_comp _ _))
  refine Eq.trans ?_ (congrArg (j.hom ≫ ·) (SSet.opFunctor.map_comp (trianglesBefore Φ a f).ι
    (Φ.δ 1)).symm)
  refine Eq.trans ?_ (Category.assoc _ _ _)
  exact (congrArg ((trianglesAfter _ _ _).ι ≫ ·) (oppositeFamily_δ 1)).trans
    (congrArg (· ≫ SSet.opFunctor.map (Φ.δ 1)) hj.symm)

variable (Φ) in
/-- The opposite of the opposite. -/
def toDoubleOpposite : Φ ⟶ oppositeFamily (oppositeFamily Φ) where
  app n := SSet.opFunctorCompOpFunctorIso.inv.app (Φ.obj n)
  naturality _ _ θ := (SSet.opFunctorCompOpFunctorIso.inv.naturality (Φ.map θ)).trans
    (congrArg (fun t => _ ≫ SSet.opFunctor.map (SSet.opFunctor.map (Φ.map (Quiver.Hom.op t))))
      (SimplexCategory.rev_map_rev_map θ.unop).symm)

section

variable (hΦ : IsSegalFamily Φ) {f : Φ _⦋1⦌ _⦋0⦌}

/-- Edges to the values of a functor that is the opposite of another one. -/
theorem exists_edge_of_op_square {A A' B B' : SSet.{u}} {G : A ⟶ A'} {H : B ⟶ B'}
    (j : A ≅ SSet.opFunctor.obj B) (k : A' ≅ SSet.opFunctor.obj B')
    (sq : G ≫ k.hom = j.hom ≫ SSet.opFunctor.map H) {x' : A' _⦋0⦌} {t' : A _⦋0⦌}
    (e' : SSet.Edge x' (G.app _ t')) :
    ∃ (x : B' _⦋0⦌) (t : B _⦋0⦌) (e : SSet.Edge (H.app _ t) x),
      SSet.opObjEquiv.symm x = k.hom.app _ x' ∧ SSet.opObjEquiv.symm t = j.hom.app _ t' ∧
        SSet.opObjEquiv.symm e.edge = k.hom.app _ e'.edge ∧
          ∀ [SSet.Quasicategory A] [SSet.Quasicategory A'] [SSet.Quasicategory B]
            [SSet.Quasicategory B'], IsCouniversalArrow H e ↔ IsUniversalArrow G e' := by
  obtain ⟨e, he⟩ := exists_opEdge_eq (carriedEdge sq e')
  refine ⟨_, SSet.opObjEquiv (j.hom.app _ t'), e, rfl, rfl, congrArg SSet.Edge.edge he, ?_⟩
  intro _ _ _ _
  have : SSet.Quasicategory (SSet.opFunctor.obj B) := SSet.JoyalHorn.quasicategory_op
  have : SSet.Quasicategory (SSet.opFunctor.obj B') := SSet.JoyalHorn.quasicategory_op
  have key := FurtherTheorems.PerfectTransforms.isUniversalArrow_carriedEdge_iff sq
    (isEquivalence_of_isIso j.hom) (isEquivalence_of_isIso k.hom).isFullyFaithful e'
  rw [← he] at key
  exact key

/-- The simplices in question form infinity-categories. -/
theorem quasicategories_of_isSegalFamily (hΦ : IsSegalFamily Φ) (a : Φ _⦋0⦌ _⦋0⦌) (f : Φ _⦋1⦌ _⦋0⦌)
    {p : Prop} (h : ∀ [SSet.Quasicategory (trianglesAfter (oppositeFamily Φ) (opSimplex f)
      (opSimplex a) : SSet.{u})] [SSet.Quasicategory (arrowsBetween (oppositeFamily Φ)
        (((oppositeFamily Φ).δ 1).app _ (opSimplex f)) (opSimplex a) : SSet.{u})]
      [SSet.Quasicategory (trianglesBefore Φ a f : SSet.{u})]
      [SSet.Quasicategory (arrowsBetween Φ a ((Φ.δ 0).app _ f) : SSet.{u})], p) : p := by
  have := hΦ.quasicategory_arrowsBetween
  have := hΦ.oppositeFamily.quasicategory_arrowsBetween
  have := quasicategory_of_rlp (hΦ.rlp_firstEdgeBefore a f)
  have := quasicategory_of_rlp (hΦ.oppositeFamily.rlp_lastEdge (opSimplex f) (opSimplex a))
  exact h

/-- A universal arrow among the arrows after the opposite of `f` is a couniversal arrow among those
before `f`. -/
theorem exists_edge_composeBefore {a : Φ _⦋0⦌ _⦋0⦌}
    {x' : (arrowsBetween (oppositeFamily Φ) (((oppositeFamily Φ).δ 1).app _ (opSimplex f))
      (opSimplex a) : SSet.{u}) _⦋0⦌}
    {t' : (trianglesAfter (oppositeFamily Φ) (opSimplex f) (opSimplex a) : SSet.{u}) _⦋0⦌}
    (e' : SSet.Edge x' ((composeAfter (oppositeFamily Φ) (opSimplex f) (opSimplex a)).app _ t')) :
    ∃ (x : (arrowsBetween Φ a ((Φ.δ 0).app _ f) : SSet.{u}) _⦋0⦌)
      (t : (trianglesBefore Φ a f : SSet.{u}) _⦋0⦌)
        (e : SSet.Edge ((composeBefore Φ a f).app _ t) x),
      x'.1 = opSimplex x.1 ∧ t'.1 = opSimplex t.1 ∧ e'.edge.1 = opSimplex e.edge.1 ∧
        (IsSegalFamily Φ → (IsCouniversalArrow (composeBefore Φ a f) e ↔
          IsUniversalArrow (composeAfter (oppositeFamily Φ) (opSimplex f) (opSimplex a)) e')) := by
  obtain ⟨j, k, sq, hj, hk⟩ := exists_iso_composeAfter_op a f
  obtain ⟨x, t, e, hx, ht, he, hu⟩ := exists_edge_of_op_square j k sq e'
  have h₁ := val_eq_of_iso_op (X := Φ _⦋1⦌) hk hx
  have h₂ := val_eq_of_iso_op (X := Φ _⦋2⦌) hj ht
  have h₃ := val_eq_of_iso_op (X := Φ _⦋1⦌) hk he
  exact ⟨x, t, e, h₁, h₂, h₃, fun hΦ => quasicategories_of_isSegalFamily hΦ a f hu⟩

/-- Conversely, a couniversal arrow among the arrows before `f` is a universal arrow among those
after the opposite of `f`. -/
theorem exists_opEdge_composeAfter {a : Φ _⦋0⦌ _⦋0⦌}
    {x : (arrowsBetween Φ a ((Φ.δ 0).app _ f) : SSet.{u}) _⦋0⦌}
    {t : (trianglesBefore Φ a f : SSet.{u}) _⦋0⦌} (e : SSet.Edge ((composeBefore Φ a f).app _ t) x)
      :
    ∃ (x' : (arrowsBetween (oppositeFamily Φ) (((oppositeFamily Φ).δ 1).app _ (opSimplex f))
        (opSimplex a) : SSet.{u}) _⦋0⦌)
      (t' : (trianglesAfter (oppositeFamily Φ) (opSimplex f) (opSimplex a) : SSet.{u}) _⦋0⦌)
      (e' : SSet.Edge x' ((composeAfter (oppositeFamily Φ) (opSimplex f) (opSimplex a)).app _ t')),
      x'.1 = opSimplex x.1 ∧ t'.1 = opSimplex t.1 ∧ e'.edge.1 = opSimplex e.edge.1 ∧
        (IsSegalFamily Φ → (IsCouniversalArrow (composeBefore Φ a f) e ↔
          IsUniversalArrow (composeAfter (oppositeFamily Φ) (opSimplex f) (opSimplex a)) e')) := by
  obtain ⟨j, k, sq, hj, hk⟩ := exists_iso_composeAfter_op a f
  have hj' : j.inv ≫ (trianglesAfter _ _ _).ι = SSet.opFunctor.map (trianglesBefore Φ a f).ι :=
    (Iso.inv_comp_eq j).2 hj.symm
  have hk' : k.inv ≫ (arrowsBetween _ _ _).ι =
      SSet.opFunctor.map (arrowsBetween Φ a ((Φ.δ 0).app _ f)).ι :=
    (Iso.inv_comp_eq k).2 hk.symm
  have sq' : SSet.opFunctor.map (composeBefore Φ a f) ≫ k.inv =
      j.inv ≫ composeAfter (oppositeFamily Φ) (opSimplex f) (opSimplex a) :=
    (Iso.comp_inv_eq k).2 ((Category.assoc _ _ _).trans ((congrArg (j.inv ≫ ·) sq).trans
      (Iso.inv_hom_id_assoc j _))).symm
  let e' : SSet.Edge (k.inv.app _ (SSet.opObjEquiv.symm x))
      ((composeAfter (oppositeFamily Φ) (opSimplex f) (opSimplex a)).app _
        (j.inv.app _ (SSet.opObjEquiv.symm t))) := ((opEdge e).map k.inv).ofEq rfl
    (ConcreteCategory.congr_hom (NatTrans.congr_app sq' (op ⦋0⦌)) (SSet.opObjEquiv.symm t))
  have hx' := ConcreteCategory.congr_hom (NatTrans.congr_app hk' (op ⦋0⦌)) (SSet.opObjEquiv.symm x)
  have ht' := ConcreteCategory.congr_hom (NatTrans.congr_app hj' (op ⦋0⦌)) (SSet.opObjEquiv.symm t)
  have he' := ConcreteCategory.congr_hom (NatTrans.congr_app hk' (op ⦋1⦌))
    (SSet.opObjEquiv.symm e.edge)
  obtain ⟨x₀, t₀, e₀, hx, ht, he, hu⟩ := exists_edge_composeBefore e'
  obtain rfl : x₀ = x := Subtype.ext (SSet.opObjEquiv.symm.injective (hx.symm.trans hx'))
  obtain rfl : t₀ = t := Subtype.ext (SSet.opObjEquiv.symm.injective (ht.symm.trans ht'))
  obtain rfl : e₀ = e := SSet.Edge.ext
    (Subtype.ext (SSet.opObjEquiv.symm.injective (he.symm.trans he')))
  exact ⟨_, _, e', hx, ht, he, hu⟩

/-- Composites of an arrow with 2-morphisms, in the opposite. -/
theorem isWhiskering_opSimplex_iff {h : Φ _⦋1⦌ _⦋0⦌} {e e' : Φ _⦋1⦌ _⦋1⦌} {t t' : Φ _⦋2⦌ _⦋0⦌} :
    IsWhiskering (Φ := oppositeFamily Φ) (opSimplex h) (opSimplex e) (opSimplex t) (opSimplex e')
      (opSimplex t') ↔ IsWhiskeringBefore h e t e' t' := by
  have i {k m : ℕ} {x y : Φ _⦋k⦌ _⦋m⦌} (h : opSimplex x = opSimplex y) : x = y :=
    SSet.opObjEquiv.symm.injective h
  have s : (oppositeFamily Φ _⦋1⦌).σ 0 (opSimplex h) = opSimplex ((Φ _⦋1⦌).σ 0 h) :=
    SSet.op_σ (Φ _⦋1⦌) 0 (SSet.opObjEquiv.symm h)
  have d (E : Φ _⦋2⦌ _⦋1⦌) :
      (oppositeFamily Φ _⦋2⦌).δ 0 (opSimplex E) = opSimplex ((Φ _⦋2⦌).δ 1 E) :=
    SSet.op_δ (Φ _⦋2⦌) 0 (SSet.opObjEquiv.symm E)
  constructor
  · rintro ⟨E, w, h₁, h₂, h₃, h₄, h₅, h₆⟩
    let E₀ : Φ _⦋2⦌ _⦋1⦌ := SSet.opObjEquiv E
    let w₀ : Φ _⦋3⦌ _⦋0⦌ := SSet.opObjEquiv w
    exact ⟨E₀, w₀, i ((δ_opSimplex 0 E₀).symm.trans (h₂.trans s)),
      i ((δ_opSimplex 2 E₀).symm.trans h₁), i ((δ_opSimplex 1 E₀).symm.trans h₃),
      i ((d E₀).symm.trans (h₄.trans (δ_opSimplex 1 w₀))), i ((δ_opSimplex 3 w₀).symm.trans h₅),
      i ((δ_opSimplex 2 w₀).symm.trans h₆)⟩
  · rintro ⟨E, w, h₁, h₂, h₃, h₄, h₅, h₆⟩
    exact ⟨opSimplex E, opSimplex w, (δ_opSimplex 2 E).trans (congrArg _ h₂),
      (δ_opSimplex 0 E).trans ((congrArg _ h₁).trans s.symm), (δ_opSimplex 1 E).trans
        (congrArg _ h₃),
      (d E).trans ((congrArg _ h₄).trans (δ_opSimplex 1 w).symm),
      (δ_opSimplex 3 w).trans (congrArg _ h₅), (δ_opSimplex 2 w).trans (congrArg _ h₆)⟩

include hΦ

/-- An arrow has a right adjoint if its opposite has one. -/
theorem HasRightAdjointArrow.of_opSimplex
    (hf : HasRightAdjointArrow (Φ := oppositeFamily Φ) (opSimplex f)) : HasRightAdjointArrow f := by
  have hΦ' := hΦ.oppositeFamily
  let b := (Φ.δ 0).app _ f
  have h₁ : ((oppositeFamily Φ).δ 1).app _ (opSimplex f) = opSimplex b := δ_opSimplex 1 f
  have h₀ : ((oppositeFamily Φ).δ 0).app _ (opSimplex f) = opSimplex ((Φ.δ 1).app _ f) :=
    δ_opSimplex 0 f
  let x : (arrowsBetween (oppositeFamily Φ) (((oppositeFamily Φ).δ 1).app _ (opSimplex f))
      (opSimplex b) : SSet.{u}) _⦋0⦌ := ⟨((oppositeFamily Φ).σ 0).app _ (opSimplex b),
    (vertex_mem_fibre_iff _ _ _).2 (Prod.ext
      ((app_map_map_eq_self (by decide) _).trans h₁.symm) (app_map_map_eq_self (by decide) _))⟩
  obtain ⟨t, e, he⟩ := hf.exists_isUniversalArrow hΦ' x
  obtain ⟨y, t', e', hw⟩ := hΦ'.exists_isWhiskering (h := opSimplex f) h₁ h₀ e
  have he' := hf.isUniversalArrow_of_isWhiskering hΦ' _ he hw
  obtain ⟨x₀, t₀, e₀, hx, ht, hee, hu⟩ := exists_edge_composeBefore e
  obtain ⟨y₀, t₀', e₀', hy, ht', hee', hu'⟩ := exists_edge_composeBefore e'
  rw [hee, ht, hee', ht', isWhiskering_opSimplex_iff] at hw
  refine hasRightAdjointArrow_of_isUniversalArrow_before hΦ ?_ ((hu hΦ).2 he) ((hu' hΦ).2 he') hw
  exact SSet.opObjEquiv.symm.injective (hx.symm.trans (σ_opSimplex b))

/-- **An arrow has a right adjoint exactly when its opposite has one.** -/
theorem hasRightAdjointArrow_opSimplex_iff :
    HasRightAdjointArrow (Φ := oppositeFamily Φ) (opSimplex f) ↔ HasRightAdjointArrow f := by
  refine ⟨.of_opSimplex hΦ, fun hf => ?_⟩
  exact .of_opSimplex hΦ.oppositeFamily (HasRightAdjointArrow.map (toDoubleOpposite Φ) hf)

/-- Composition of the arrows before a left adjoint with it has universal arrows to the opposite. -/
theorem HasRightAdjointArrow.exists_isUniversalArrow_before (hf : HasRightAdjointArrow f)
    {a : Φ _⦋0⦌ _⦋0⦌} (x : (arrowsBetween Φ a ((Φ.δ 0).app _ f) : SSet.{u}) _⦋0⦌) :
    ∃ (t : (trianglesBefore Φ a f : SSet.{u}) _⦋0⦌)
      (e : SSet.Edge ((composeBefore Φ a f).app _ t) x),
      IsCouniversalArrow (composeBefore Φ a f) e := by
  have hf' := (hasRightAdjointArrow_opSimplex_iff hΦ).2 hf
  let x' : (arrowsBetween (oppositeFamily Φ) (((oppositeFamily Φ).δ 1).app _ (opSimplex f))
      (opSimplex a) : SSet.{u}) _⦋0⦌ := ⟨opSimplex x.1, by
    rw [δ_opSimplex, arrowsBetween_opSimplex]
    exact x.2⟩
  obtain ⟨t', e', he'⟩ := hf'.exists_isUniversalArrow hΦ.oppositeFamily x'
  obtain ⟨x₀, t, e, hx, -, -, hu⟩ := exists_edge_composeBefore e'
  obtain rfl : x = x₀ := Subtype.ext (SSet.opObjEquiv.symm.injective hx)
  exact ⟨t, e, (hu hΦ).2 he'⟩

/-- They stay universal under composition with the arrows that come first. -/
theorem HasRightAdjointArrow.isUniversalArrow_of_isWhiskeringBefore (hf : HasRightAdjointArrow f)
    {a b : Φ _⦋0⦌ _⦋0⦌} {x : (arrowsBetween Φ a ((Φ.δ 0).app _ f) : SSet.{u}) _⦋0⦌}
    {y : (arrowsBetween Φ b ((Φ.δ 0).app _ f) : SSet.{u}) _⦋0⦌}
    {t : (trianglesBefore Φ a f : SSet.{u}) _⦋0⦌} {t' : (trianglesBefore Φ b f : SSet.{u}) _⦋0⦌}
    {e : SSet.Edge ((composeBefore Φ a f).app _ t) x}
    {e' : SSet.Edge ((composeBefore Φ b f).app _ t') y} (h : Φ _⦋1⦌ _⦋0⦌)
    (he : IsCouniversalArrow (composeBefore Φ a f) e)
    (hw : IsWhiskeringBefore h e.edge.1 t.1 e'.edge.1 t'.1) :
    IsCouniversalArrow (composeBefore Φ b f) e' := by
  have hf' := (hasRightAdjointArrow_opSimplex_iff hΦ).2 hf
  obtain ⟨x₀, t₀, e₀, -, ht, hee, hu⟩ := exists_opEdge_composeAfter e
  obtain ⟨y₀, t₀', e₀', -, ht', hee', hu'⟩ := exists_opEdge_composeAfter e'
  refine (hu' hΦ).2 (hf'.isUniversalArrow_of_isWhiskering hΦ.oppositeFamily (opSimplex h)
    ((hu hΦ).1 he) ?_)
  rw [hee, ht, hee', ht']
  exact isWhiskering_opSimplex_iff.2 hw

end

end Supplements

end
