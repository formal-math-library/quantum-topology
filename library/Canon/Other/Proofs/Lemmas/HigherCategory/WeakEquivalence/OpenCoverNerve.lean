import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.MappingSimplexContractible
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.SmallSimplices
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Contraction
import Mathlib.Topology.Homotopy.Contractible

/-!
# The nerve of an open cover with meets

For an ordered open cover by contractible sets in which two members around a point have a greatest
lower bound containing their intersection, the mapping simplex of the singular simplices in the
members projects by weak equivalences to the nerve of the order and to the singular simplices of
the space.

## Main results

* `Canon.singularIn.isWeakEquivalence_snd`
* `Canon.singularIn.isWeakEquivalence_fst`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits TopologicalSpace
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd)

namespace Canon

variable {X : TopCat.{0}}

theorem toSSetObjEquiv_map_apply {L L' : SimplexCategoryᵒᵖ} (φ : L ⟶ L')
    (σ : (TopCat.toSSet.obj X).obj L) (z : TopologicalSimplex L'.unop.len) :
    X.toSSetObjEquiv L' ((TopCat.toSSet.obj X).map φ σ) z =
      X.toSSetObjEquiv L σ (TopologicalSimplex.map φ.unop z) := by
  rfl

/-- The singular simplices in a set. -/
def singularIn (U : Set X) : (TopCat.toSSet.obj X).Subcomplex where
  obj L := {σ | ∀ z, X.toSSetObjEquiv L σ z ∈ U}
  map φ σ hσ z := by
    rw [toSSetObjEquiv_map_apply]
    exact hσ _

namespace singularIn

theorem mono {U V : Set X} (h : U ⊆ V) : singularIn U ≤ singularIn V :=
  fun _ _ hσ z ↦ h (hσ z)

/-- The singular simplices in a contractible set are weakly contractible. -/
theorem isContractible {U : Set X} [ContractibleSpace U] :
    IsContractibleSSet (singularIn U : SSet.{0}) := by
  obtain ⟨c, ⟨H⟩⟩ := id_nullhomotopic U
  let time {L : SimplexCategoryᵒᵖ} (e : (Δ[1] : SSet.{0}).obj L) :
      C(TopologicalSimplex L.unop.len, unitInterval) :=
    ⟨fun z ↦ ⟨(TopologicalSimplex.map (SSet.stdSimplex.objEquiv e) z).1 0,
      (TopologicalSimplex.map (SSet.stdSimplex.objEquiv e) z).2.1 0,
      stdSimplex.le_one _ 0⟩,
      ((continuous_apply 0).comp (continuous_subtype_val.comp
        (TopologicalSimplex.map (SSet.stdSimplex.objEquiv e)).continuous)).subtype_mk _⟩
  let point {L : SimplexCategoryᵒᵖ} (σ : (singularIn U : SSet.{0}).obj L) :
      C(TopologicalSimplex L.unop.len, U) :=
    ⟨fun z ↦ ⟨X.toSSetObjEquiv L σ.1 z, σ.2 z⟩,
      (X.toSSetObjEquiv L σ.1).continuous.subtype_mk _⟩
  let toCone {L : SimplexCategoryᵒᵖ} (g : C(TopologicalSimplex L.unop.len, U)) :
      (singularIn U : SSet.{0}).obj L :=
    ⟨(X.toSSetObjEquiv L).symm ((ContinuousMap.restrict U (ContinuousMap.id X)).comp g),
      fun z ↦ by rw [Equiv.apply_symm_apply]; exact (g z).2⟩
  have ext : ∀ {L : SimplexCategoryᵒᵖ} {a b : (singularIn U : SSet.{0}).obj L},
      (∀ z, X.toSSetObjEquiv L a.1 z = X.toSSetObjEquiv L b.1 z) → a = b := fun h ↦
    Subtype.ext ((X.toSSetObjEquiv _).injective (ContinuousMap.ext h))
  have hcone : ∀ {L : SimplexCategoryᵒᵖ} (g : C(TopologicalSimplex L.unop.len, U)) z,
      X.toSSetObjEquiv L (toCone g).1 z = (g z).1 := fun g z ↦
    congrArg (· z) ((X.toSSetObjEquiv _).apply_symm_apply _)
  let p : (Δ[0] : SSet.{0}) ⟶ (singularIn U : SSet.{0}) :=
    { app := fun L ↦ ↾fun _ ↦ toCone (ContinuousMap.const _ c)
      naturality := fun L L' φ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ ext fun z ↦ by
        refine (hcone _ z).trans (Eq.trans ?_ (toSSetObjEquiv_map_apply φ _ z).symm)
        exact (hcone _ _).symm }
  refine .of_homotopy_inverse _ p
    { h :=
        { app := fun L ↦ ↾fun q ↦ toCone (H.toContinuousMap.comp
            ((time q.2).prodMk (point q.1)))
          naturality := fun L L' φ ↦ ConcreteCategory.hom_ext _ _ fun q ↦ ext fun z ↦ ?_ }
      h₀ := ?_
      h₁ := ?_
      rel := SSet.hom_ext fun _ ↦ by ext ⟨⟨x, hx⟩, _⟩; simp at hx }
    { h := SSet.stdSimplex.isTerminalObj₀.from _
      h₀ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      h₁ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      rel := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ }
  · refine (hcone _ z).trans ?_
    refine Eq.trans ?_ ((toSSetObjEquiv_map_apply φ _ z).trans (hcone _ _)).symm
    show (H (time _ z, point _ z)).1 = (H (time q.2 _, point q.1 _)).1
    congr 3
    refine Subtype.ext ?_
    show (TopologicalSimplex.map (SSet.stdSimplex.objEquiv
          ((Δ[1] : SSet.{0}).map φ q.2)) z).1 0 = _
    rw [SSet.stdSimplex.map_apply, Equiv.apply_symm_apply, TopologicalSimplex.map_comp]
    rfl
  · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun q ↦ ext fun z ↦ ?_
    refine (hcone _ z).trans (Eq.trans ?_ (hcone _ z).symm)
    show (H (time (SSet.stdSimplex.const 1 0 L) z, point q z)).1 = c.1
    have : time (L := L) (SSet.stdSimplex.const 1 0 L) z = 1 :=
      Subtype.ext ((congrArg (fun w : TopologicalSimplex 1 ↦ w.1 0)
        (TopologicalSimplex.map_const_apply 0 z)).trans (Pi.single_eq_same (M := fun _ ↦ ℝ) 0 1))
    rw [this, H.apply_one]
    rfl
  · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun q ↦ ext fun z ↦ ?_
    refine (hcone _ z).trans ?_
    show (H (time (SSet.stdSimplex.const 1 1 L) z, point q z)).1 = (point q z).1
    have : time (L := L) (SSet.stdSimplex.const 1 1 L) z = 0 :=
      Subtype.ext ((congrArg (fun w : TopologicalSimplex 1 ↦ w.1 0)
        (TopologicalSimplex.map_const_apply 1 z)).trans
        (Pi.single_eq_of_ne (M := fun _ ↦ ℝ) (show (0 : Fin 2) ≠ 1 by decide) 1))
    rw [this, H.apply_zero]
    rfl

variable {P : Type} [PartialOrder P] (U : P → Set X)

/-- The family of singular simplices in the members, on the vertices of the nerve. -/
abbrev family : (nerve P) _⦋0⦌ → (TopCat.toSSet.obj X).Subcomplex :=
  fun t ↦ singularIn (U (t.obj 0))

theorem family_mono (hU : Monotone U) (e : (nerve P) _⦋1⦌) :
    family U ((nerve P).δ 1 e) ≤ family U ((nerve P).δ 0 e) :=
  mono (hU e.hom.le)

/-- The projection to the singular simplices of the space. -/
theorem isWeakEquivalence_snd (hopen : ∀ p, IsOpen (U p)) (hcover : ∀ x, ∃ p, x ∈ U p)
    (hmeet : ∀ p q, (U p ∩ U q).Nonempty → ∃ r, IsGLB {p, q} r ∧ U p ∩ U q ⊆ U r) :
    IsWeakEquivalence ((SSet.mappingSimplex (family U)).ι ≫ snd _ _) := by
  let A : (TopCat.toSSet.obj X).Subcomplex :=
    { obj := fun L ↦ {σ | ∃ p, σ ∈ (singularIn (U p)).obj L}
      map := fun φ σ ⟨p, hp⟩ ↦ ⟨p, (singularIn (U p)).map φ hp⟩ }
  have hA : ∀ t, family U t ≤ A := fun t L σ hσ ↦ ⟨_, hσ⟩
  have h₁ : IsWeakEquivalence (SSet.mappingSimplex.toUnion (family U) A hA) := by
    refine SSet.mappingSimplex.isWeakEquivalence_toUnion _ A hA fun {m} σ ⟨p₀, hp₀⟩ ↦ ?_
    let Q : ObjectProperty P := fun p ↦ σ ∈ (singularIn (U p)).obj (op ⦋m⦌)
    let z₀ : TopologicalSimplex m := stdSimplex.vertex 0
    have hne : ∀ p : Q.FullSubcategory, (U p.1 ∩ U p₀).Nonempty :=
      fun p ↦ ⟨_, p.2 z₀, hp₀ z₀⟩
    choose r hr hsub using fun p : Q.FullSubcategory ↦ hmeet p.1 p₀ (hne p)
    have hQ : ∀ p, Q (r p) := fun p z ↦ hsub p ⟨p.2 z, hp₀ z⟩
    have hc : IsWeakEquivalence (terminal.from (nerve Q.FullSubcategory)) :=
      isWeakEquivalence_terminalFrom_nerve_of_subsingleton (fun p ↦ ⟨r p, hQ p⟩) ⟨p₀, hp₀⟩
        (fun X Y ↦ ⟨fun f g ↦ ObjectProperty.hom_ext _ (Subsingleton.elim _ _)⟩)
        (fun p ↦ ⟨ObjectProperty.homMk (homOfLE ((hr p).1 (Set.mem_insert _ _)))⟩)
        (fun p ↦ ⟨ObjectProperty.homMk (homOfLE ((hr p).1 (Set.mem_insert_of_mem _ rfl)))⟩)
        fun {p q} f ↦ ⟨ObjectProperty.homMk (homOfLE ((hr q).2 (by
          rintro x (rfl | rfl)
          · exact ((hr p).1 (Set.mem_insert _ _)).trans f.hom.le
          · exact (hr p).1 (Set.mem_insert_of_mem _ rfl))))⟩
    let u : (SSet.indexPart (family U) σ : SSet.{0}) ⟶ nerve Q.FullSubcategory :=
      { app := fun L ↦ ↾fun c ↦ Q.lift c.1 c.2
        naturality := fun _ _ _ ↦ rfl }
    have : IsIso u := ⟨⟨{ app := fun L ↦ ↾fun c ↦ ⟨c ⋙ Q.ι, fun i ↦ (c.obj i).property⟩
                          naturality := fun _ _ _ ↦ rfl }, rfl, rfl⟩⟩
    have := (IsWeakEquivalence.of_isIso u).comp hc
    rwa [terminal.comp_from] at this
  have h₂ : IsWeakEquivalence A.ι := by
    refine AffinePullback.isWeakEquivalence_of_openCover
      (fun {m n} g σ ↦ (X.toSSetObjEquiv (op ⦋m⦌)).symm ((X.toSSetObjEquiv (op ⦋n⦌) σ).comp g))
      (fun {m n} α σ ↦ (Equiv.symm_apply_eq _).2 (ContinuousMap.ext fun z ↦
        (toSSetObjEquiv_map_apply α.op σ z).symm))
      (fun v u σ ↦ by rw [Equiv.apply_symm_apply, ContinuousMap.comp_assoc])
      (fun {m n} g σ ⟨p, hp⟩ ↦ ⟨p, fun z ↦ by rw [Equiv.apply_symm_apply]; exact hp (g z)⟩)
      fun n σ ↦ ⟨P, fun p ↦ X.toSSetObjEquiv (op ⦋n⦌) σ ⁻¹' U p,
        fun p ↦ (hopen p).preimage (X.toSSetObjEquiv (op ⦋n⦌) σ).continuous,
        fun z ↦ hcover _,
        fun m g p hg ↦ ⟨p, fun z ↦ by rw [Equiv.apply_symm_apply]; exact hg ⟨z, rfl⟩⟩⟩
  have e : SSet.mappingSimplex.toUnion (family U) A hA ≫ A.ι =
      (SSet.mappingSimplex (family U)).ι ≫ snd _ _ := by
    rw [SSet.mappingSimplex.toUnion]
    exact Subfunctor.lift_ι _ _
  rw [← e]
  exact h₁.comp h₂

/-- The projection to the nerve of the order. -/
theorem isWeakEquivalence_fst (hU : Monotone U) [∀ p, ContractibleSpace (U p)] :
    IsWeakEquivalence ((SSet.mappingSimplex (family U)).ι ≫ fst _ _) :=
  SSet.mappingSimplex.isWeakEquivalence_fst_of_isContractible (family_mono U hU)
    fun _ ↦ isContractible

end singularIn

end Canon
