/-
The endomorphisms of a commutative monoid as a module over itself.
-/
import Canon.Lemmas.ChainFactorization.SelfEndomorphisms
import Canon.Models.FurtherNotions.SetEndomorphisms.Additions
import Canon.Models.FurtherNotions.SetEndomorphisms.CommutativeMonoid

/-!
# The endomorphisms of a commutative monoid as a module over itself

## Main results

* `FurtherNotions.SetEndomorphisms.exists_add`: an element that acts on a commutative monoid, as a
  module over itself, acts by adding an element of the monoid.
* `FurtherNotions.SetEndomorphisms.exists_isModuleCentralizer`: a commutative monoid is the
  centralizer of its own identity.
-/

open CategoryTheory CategoryTheory.Prod SSet Simplicial MonoidalCategory CartesianMonoidalCategory
  Opposite InfinityCat ChainFactorization FieldTheoryResults.DefectTriple FurtherTheory.SetCentres

noncomputable section

namespace FurtherNotions.SetEndomorphisms

variable {M : Type} [AddCommMonoid M]
  (z : (selfActions (𝟙 NFin.{1}) TypeProd.proj (monoidAlgebra M) (nerveEquiv.symm one) :
    SSet.{1}) _⦋0⦌)

/-- At the module colour an action on the monoid has the copies of the monoid as values. -/
theorem slice_reading : slice (reading arrowsIso z) (nerveEquiv.symm smallModule) =
    copies M (Under.forget one) := by
  have h : atModule (Under one) ≫ reading arrowsIso z = nerveMap (copies M (Under.forget one)) :=
    (atModule_reading arrowsIso z).trans
      (congrArg (· ≫ monoidAlgebra M) (underToSlice_comp_forget one))
  refine NerveCone.nerveMap_injective (Eq.trans ?_ h)
  exact Eq.trans (b := nerveMap (functorOfNerveMap (atModule (Under one) ≫ reading arrowsIso z)))
    rfl (nerveMap_functorOfNerveMap _)

/-- The elements of the monoid at the module colour. -/
def elementAt {k : Under one} (v : (totals (reading arrowsIso z)).obj (smallModule, k))
    (b : Fin k.right.card) : M :=
  Subtype.val (p := fun m => m ∈ (⊤ : AddSubmonoid M))
    (total.map ((eqToHom (slice_reading z)).app k) v b)

/-- The elements at the module colour are all families of elements. -/
theorem bijective_elementAt (k : Under one) : Function.Bijective (elementAt z (k := k)) := by
  have h : Function.Bijective (total.map ((eqToHom (slice_reading z)).app k)) :=
    (isIso_iff_bijective _).1 inferInstance
  refine ⟨fun v v' hv => h.1 (funext fun b => Subtype.ext (congrFun hv b)), fun m => ?_⟩
  obtain ⟨v, hv⟩ := h.2 fun b => ⟨m b, AddSubmonoid.mem_top _⟩
  exact ⟨v, funext fun b => congrArg (fun w : ∀ b : Fin k.right.card, (⊤ : AddSubmonoid M) =>
    (w b : M)) hv⟩

/-- Along a morphism the elements over each point are added. -/
theorem elementAt_onArrow {k l : Under one} (f : k ⟶ l) (v) (b' : Fin l.right.card) :
    elementAt z (onArrow (totals (reading arrowsIso z)) smallModule f v) b' =
      ∑ b with f.right b = some b', elementAt z v b := by
  have e : onArrow (totals (reading arrowsIso z)) smallModule f =
      total.map ((slice (reading arrowsIso z) (nerveEquiv.symm smallModule)).map f) :=
    congrArg (fun e => total.map (pairMap (reading arrowsIso z) e f)) (nerve.edgeMk_id smallModule)
  have h := ConcreteCategory.congr_hom
    ((Functor.whiskerRight (eqToHom (slice_reading z)) total).naturality f) v
  let N (k : Under one) (_ : Fin ((Under.forget one).obj k).card) : AddSubmonoid M := ⊤
  have h' := total_map_ofTotal (X := fun b => N k b) (Y := fun b => N l b)
    (isLocal_sumMap ((Under.forget one).map f) (P := N k) (Q := N l) fun _ _ _ => le_rfl)
      (total.map ((eqToHom (slice_reading z)).app k) v)
  refine (congrArg (fun w => Subtype.val (p := fun m => m ∈ (⊤ : AddSubmonoid M))
    (total.map ((eqToHom (slice_reading z)).app l) w b')) (ConcreteCategory.congr_hom e v)).trans ?_
  exact congrArg (fun w : ∀ b, N l b => (w b' : M)) (h.trans h')

/-- At the identity these are the elements of the algebra. -/
theorem element_reading (v : (totals (reading arrowsIso z)).obj (smallModule, firstArrow)) :
    element (ofModule (reading_module arrowsIso z arrowsIso_id) v) = elementAt z v (0 : Fin 1) := by
  have e := eqToHom_app (slice_reading z) firstArrow
  exact congrArg (fun φ : nerveEquiv ((reading arrowsIso z).app (op ⦋0⦌)
    (nerveEquiv.symm smallModule, nerveEquiv.symm firstArrow)) ⟶
      (copies M (Under.forget one)).obj firstArrow => Subtype.val
        (p := fun m => m ∈ (⊤ : AddSubmonoid M)) (total.map φ v (0 : Fin 1))) e.symm

/-- The first of two points, as an arrow out of one point. -/
abbrev firstOfTwo : Under one :=
  Under.mk (show one ⟶ FinPtd.of 2 from fun _ => some (0 : Fin 2))

/-- The arrow to the base point. -/
abbrev nullArrow : Under one :=
  Under.mk (show one ⟶ one from fun _ => none)

/-- The morphisms from the first of two points to an arrow to one point. -/
def fromTwo {k : one ⟶ one} (φ : Fin 2 → Option (Fin 1)) (h : φ 0 = k (0 : Fin 1)) :
    firstOfTwo ⟶ Under.mk k :=
  Under.homMk (show FinPtd.of 2 ⟶ one from φ) (funext fun (i : Fin 1) => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact h)

/-- **An element of an action on a commutative monoid, as a module over itself, acts by adding an
element of the monoid.** -/
theorem exists_add {w} {α} (hw : ActsBy arrowsIso z arrowsIso_id w α) :
    ∃ m, ∀ y, element (α y) = m + element y := by
  let F := totals (reading arrowsIso z)
  have hF : IsAction firstArrow (IsNull (Under.forget one) firstArrow) F :=
    isAction_totals isPointed_arrows (reading_comp_proj arrowsIso z arrowsIso_forget)
      (isPointedAction_reading arrowsIso z) Under.mkIdInitial
  let ι : firstArrow ⟶ firstOfTwo := Under.mkIdInitial.to _
  let fold : firstOfTwo ⟶ firstArrow := fromTwo (fun _ => some 0) rfl
  let ρ₀ : firstOfTwo ⟶ firstArrow := fromTwo (fun i => if i = 0 then some 0 else none) rfl
  let ρ₁ : firstOfTwo ⟶ nullArrow := fromTwo (fun i => if i = 1 then some 0 else none) rfl
  obtain ⟨y₀, hy₀⟩ := bijective_element.2 (0 : M)
  refine ⟨element (α y₀), fun y => ?_⟩
  obtain ⟨v, hv⟩ := (bijective_elementAt z firstOfTwo).2
    fun i : Fin 2 => if i = 0 then 0 else element y
  obtain ⟨x, hx⟩ := (hF.bijective firstOfTwo).2 (onArrow F _ ι w, v)
  have hx₁ : onFamily F _ SmallFamily.toAlgebra x = onArrow F _ ι w := congrArg Prod.fst hx
  have hx₂ : onFamily F _ SmallFamily.projection x = v := congrArg Prod.snd hx
  -- the elements along a morphism out of two points
  have sum {k : one ⟶ one} (φ : Fin 2 → Option (Fin 1)) (h : φ 0 = k (0 : Fin 1))
      (u : F.obj (smallModule, firstOfTwo)) :
      elementAt z (onArrow F _ (fromTwo φ h) u) (0 : Fin 1) =
        (if φ 0 = some 0 then elementAt z u (0 : Fin 2) else 0) +
          if φ 1 = some 0 then elementAt z u (1 : Fin 2) else 0 :=
    (elementAt_onArrow z (fromTwo φ h) u (0 : Fin 1)).trans (sum_two φ (elementAt z u))
  -- the action along a morphism to the identity
  have act (g : firstOfTwo ⟶ firstArrow) :
      elementAt z (onArrow F _ g (onFamily F _ SmallFamily.action x)) (0 : Fin 1) =
        element (α (ofModule (reading_module arrowsIso z arrowsIso_id) (onArrow F _ g v))) := by
    have hg : onFamily F _ SmallFamily.toAlgebra (onArrow F _ g x) = w := by
      rw [onFamily_onArrow, hx₁, ← onArrow_comp, Under.mkIdInitial.hom_ext (ι ≫ g) (𝟙 _),
        onArrow_id]
    rw [← onFamily_onArrow, ← element_reading, hw _ hg, onFamily_onArrow, hx₂]
  have v₀ : elementAt z v (0 : Fin 2) = 0 := congrFun hv (0 : Fin 2)
  have v₁ : elementAt z v (1 : Fin 2) = element y := congrFun hv (1 : Fin 2)
  have e₀ : elementAt z (onFamily F _ SmallFamily.action x) (0 : Fin 2) = element (α y₀) := by
    have h : ofModule (reading_module arrowsIso z arrowsIso_id) (onArrow F _ ρ₀ v) = y₀ :=
      bijective_element.1 (by rw [element_reading, sum, v₀, hy₀]; simp)
    have h' := (sum _ _ _).symm.trans (act ρ₀)
    rw [h] at h'
    simpa using h'
  have e₁ : elementAt z (onFamily F _ SmallFamily.action x) (1 : Fin 2) = element y := by
    have hn : IsNull (Under.forget one) firstArrow nullArrow := fun f i =>
      congrFun ((Category.id_comp f.right).symm.trans (Under.w f)) i
    obtain ⟨c⟩ := hF.nonempty nullArrow
    have h : onArrow F _ ρ₁ (onFamily F _ SmallFamily.action x) = onArrow F _ ρ₁ v := by
      rw [← onFamily_onArrow,
        hF.action_of_unit ((hF.null hn).elim _ (onFamily F _ SmallFamily.unit c)),
        onFamily_onArrow, hx₂]
    have h' := (sum _ _ _).symm.trans ((congrArg (fun u => elementAt z u (0 : Fin 1)) h).trans
      (sum _ _ _))
    rw [v₁] at h'
    simpa using h'
  have h : ofModule (reading_module arrowsIso z arrowsIso_id) (onArrow F _ fold v) = y :=
    bijective_element.1 (by rw [element_reading, sum, v₀, v₁]; simp)
  have h' := (sum _ _ _).symm.trans (act fold)
  rw [h, e₀, e₁] at h'
  simpa using h'.symm

/-- **A commutative monoid is the centralizer of its own identity.** -/
theorem exists_isModuleCentralizer (M : Type) [AddCommMonoid M] :
    ∃ f, IsModuleCentralizer (𝟙 NFin.{1}) TypeProd.proj (monoidAlgebra M) (nerveEquiv.symm one) f ∧
      Nonempty ((∀ i, (nerveEquiv (f.app (op ⦋0⦌) pointedModules.algebra)).mem i) ≃ M) := by
  obtain ⟨z, hz⟩ := exists_monoidAction M
  refine ⟨_, ⟨TypeProd.isSymmetricMonoidal_proj, isOperadMap_monoidAlgebra M, z, rfl,
    isHomTerminal_selfActions arrowsIso_id arrowsIso_forget isPointed_arrows
      Under.mkIdInitial (fun x i => ⟨⟨0, AddSubmonoid.mem_top _⟩⟩) fun z' w α hw => ?_⟩, ?_⟩
  · obtain ⟨m, hm⟩ := exists_add z' hw
    have key : ∀ Φ (_ : Φ = monoidPairing M) (h : nerveEquiv (Φ.app (op ⦋0⦌)
        (nerveEquiv.symm smallModule, nerveEquiv.symm firstArrow)) =
          nerveEquiv ((monoidAlgebra M).app (op ⦋0⦌) (nerveEquiv.symm one))),
        ∃! u, ActsThrough h u α := by
      rintro _ rfl h
      exact existsUnique_actsThrough h m hm
    exact key _ hz _
  · have h₁ : smallToPointed.{1}.app (op ⦋0⦌) (nerveEquiv.symm SmallFamily.algebra) =
        pointedModules.algebra := Subtype.ext (Subtype.ext (ComposableArrows.ext₀ rfl))
    have h := (identity_app arrowsIso z arrowsIso_id SmallFamily.algebra).trans
      (congrArg (fun Φ => Φ.app (op ⦋0⦌)
        (nerveEquiv.symm SmallFamily.algebra, nerveEquiv.symm firstArrow)) hz)
    rw [h₁] at h
    exact (congrArg (fun x => Nonempty ((∀ i, (nerveEquiv x).mem i) ≃ M)) h).mpr
      ⟨Equiv.ofBijective _ bijective_valueAt⟩

end FurtherNotions.SetEndomorphisms

end
