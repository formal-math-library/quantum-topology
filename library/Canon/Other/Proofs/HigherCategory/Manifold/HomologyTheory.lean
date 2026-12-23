import Canon.Other.Proofs.HigherCategory.Manifold.FunctorCategory
import Canon.Other.Proofs.Lemmas.Manifold.Collar.Gluing

/-!
# Homology theories for manifolds and factorization homology

Homology theories are the symmetric monoidal functors on manifolds which satisfy excision: they
send a collar-gluing to the two-sided bar construction of its pieces over the collar. A functor
computes factorization homology when its value at every manifold is the colimit of its values on
the disks over it.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite TopologicalSpace Simplicial

namespace Canon

/-- The index of the bar construction: the complements in `[-1, 1]` of finitely many, at least one,
closed intervals of the open interval, ordered by inclusion. Such a set is a half-open interval at
each end together with finitely many open intervals between them: the images of embedded intervals
over `[-1, 1]` meeting both ends. Among the open subsets which leave out an inner point, as every
image of embedded intervals does after shrinking, they are final. -/
def BarOpen : Type :=
  {carrier : Set (Set.Icc (-1 : ℝ) 1) // ∃ (l : ℕ) (p q : Fin (l + 1) → ℝ),
    (∀ i, -1 < p i ∧ p i ≤ q i ∧ q i < 1) ∧
      ∀ t, t ∈ carrier ↔ ∀ i, (t : ℝ) ∉ Set.Icc (p i) (q i)}

/-- The open subset of the interval. -/
def BarOpen.carrier (U : BarOpen) : Set (Set.Icc (-1 : ℝ) 1) :=
  U.1

theorem BarOpen.ext {U V : BarOpen} (h : U.carrier = V.carrier) : U = V :=
  Subtype.ext h

instance : PartialOrder BarOpen :=
  PartialOrder.lift BarOpen.carrier fun _ _ ↦ BarOpen.ext

namespace IsCollarGluing

variable {n : ℕ} {M : Type} [TopologicalSpace M] {f : C(M, Set.Icc (-1 : ℝ) 1)}

/-- The preimage of a member of the index of the bar construction, as a finitary open subset. -/
noncomputable def preimage (h : IsCollarGluing n f) (U : BarOpen) : FinitaryOpens n M :=
  ⟨⟨f ⁻¹' U.carrier, by
      obtain ⟨U, l, p, q, -, hU⟩ := U
      have hpre : f ⁻¹' U = ⋂ i, ((fun x ↦ (f x : ℝ)) ⁻¹' Set.Icc (p i) (q i))ᶜ := by
        ext x
        simp [hU]
      show IsOpen (f ⁻¹' U)
      rw [hpre]
      exact isOpen_iInter_of_finite fun i ↦
        (isClosed_Icc.preimage (continuous_subtype_val.comp f.continuous)).isOpen_compl⟩, by
    obtain ⟨U, l, p, q, hpq, hU⟩ := U
    refine (h.finitary_preimage (List.ofFn fun i ↦ (p i, q i)) (fun i hi ↦ ?_) (-2) 2).of_homeomorph
      (Homeomorph.setCongr (Set.ext fun x ↦ ⟨fun hx ↦ (hU (f x)).2 fun i ↦ ?_, fun hx ↦ ?_⟩))
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hi
      exact (hpq j).2.1
    · exact hx.2.2 (p i, q i) (List.mem_ofFn.2 ⟨i, rfl⟩)
    · refine ⟨by linarith [(f x).2.1], by linarith [(f x).2.2], fun i hi ↦ ?_⟩
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hi
      exact (hU (f x)).1 hx j⟩

theorem monotone_preimage (h : IsCollarGluing n f) : Monotone h.preimage :=
  fun _ _ hUV _ hx ↦ hUV hx

/-- The whole manifold, as a finitary open subset. -/
def whole (h : IsCollarGluing n f) : FinitaryOpens n M :=
  ⟨⊤, h.finitary.of_homeomorph (Homeomorph.Set.univ M).symm⟩

/-- The chain of finitary open subsets made from a chain of the index of the bar construction by
replacing the members over `1` of the interval with the whole manifold. -/
noncomputable def coconeChain (h : IsCollarGluing n f) {a : SimplexCategory}
    (σ : ComposableArrows BarOpen a.len) (t : a ⟶ ⦋1⦌) :
    ComposableArrows (FinitaryOpens n M) a.len :=
  Monotone.functor (f := fun i ↦ if t.toOrderHom i = 0 then h.preimage (σ.obj i) else h.whole)
    fun i j hij ↦ by
      dsimp only
      split_ifs with hi hj hj
      · exact h.monotone_preimage (leOfHom (σ.map (homOfLE hij)))
      · exact fun x _ ↦ Set.mem_univ x
      · exact absurd (le_antisymm (hj ▸ t.toOrderHom.monotone hij) (Fin.zero_le _)) hi
      · exact le_rfl

/-- The two-sided bar diagram of a collar-gluing, sending a member of its index to the preimage. -/
noncomputable def barDiagram (h : IsCollarGluing n f) :
    SSet.uliftFunctor.{1, 0}.obj (nerve BarOpen) ⟶ (manifoldDiagram n).obj ⟨1⟩ :=
  SSet.uliftFunctor.{1, 0}.map (nerveMap h.monotone_preimage.functor) ≫
    FinitaryOpens.toManifolds n M

/-- The cocone on the bar diagram with the whole manifold at its cone point, given by inclusions. -/
noncomputable def barCocone (h : IsCollarGluing n f) : (SSet.coconeSpace_o h.barDiagram) _⦋0⦌ :=
  SSet.coconeSpace_o.ofHomotopy
    (x := (FinitaryOpens.toManifolds n M).app _ ⟨ComposableArrows.mk₀ h.whole⟩)
    { h :=
        { app := fun a ↦ ↾fun z ↦ (FinitaryOpens.toManifolds n M).app a
            ⟨h.coconeChain z.1.down (SSet.stdSimplex.objEquiv z.2)⟩
          naturality := fun a b g ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
            refine Eq.trans ?_ (NatTrans.naturality_apply (FinitaryOpens.toManifolds n M) g _)
            rfl }
      h₀ := NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ by
        show (FinitaryOpens.toManifolds n M).app a _ = (FinitaryOpens.toManifolds n M).app a _
        refine congrArg _ (congrArg ULift.up (CategoryTheory.Functor.ext (fun i ↦ ?_)
          fun _ _ _ ↦ Subsingleton.elim _ _))
        show (if (0 : Fin 2) = 0 then h.preimage (σ.down.obj i) else h.whole) = _
        exact if_pos rfl)
      h₁ := NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ by
        refine Eq.trans ?_ (NatTrans.naturality_apply (FinitaryOpens.toManifolds n M)
          (SimplexCategory.const a.unop ⦋0⦌ 0).op _)
        show (FinitaryOpens.toManifolds n M).app a _ = (FinitaryOpens.toManifolds n M).app a _
        refine congrArg _ (congrArg ULift.up (CategoryTheory.Functor.ext (fun i ↦ ?_)
          fun _ _ _ ↦ Subsingleton.elim _ _))
        show (if (1 : Fin 2) = 0 then h.preimage (σ.down.obj i) else h.whole) = h.whole
        exact if_neg (by decide))
      rel := NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun p ↦ p.1.2.elim) }

end IsCollarGluing

variable {n : ℕ} {V : SymmetricMonoidalQuasicategory.{1}}

/-- The functor of underlying `∞`-categories of a symmetric monoidal functor on manifolds. -/
noncomputable abbrev manifoldValue (F : (ManifoldFunctor n V) _⦋0⦌) :
    (manifoldDiagram n).obj ⟨1⟩ ⟶ V.underlying :=
  RelativeNerve.fibreMap F ⟨1⟩

/-- A symmetric monoidal functor on manifolds satisfies excision if for every collar-gluing it
carries the cocone on the bar diagram to a colimit cocone: its value on the whole manifold is the
two-sided bar construction of its values on the two pieces over that on the collar.


-/
def SatisfiesExcision (F : (ManifoldFunctor n V) _⦋0⦌) : Prop :=
  ∀ (M : Type) [TopologicalSpace M] (f : C(M, Set.Icc (-1 : ℝ) 1)) (h : IsCollarGluing n f),
    SSet.IsColimitCocone_o ((SSet.coconeSpace_o.map _ (manifoldValue F)).app _ h.barCocone)

/-- A symmetric monoidal functor `F` on manifolds is factorization homology with coefficients in
the disk algebra `A` if its restriction to disk unions is equivalent to `A` and at every manifold it
carries the tautological cocone on the disks over the manifold to a colimit cocone.


-/
def IsFactorizationHomology (A : (UnframedDiskAlgebra n V) _⦋0⦌)
    (F : (ManifoldFunctor n V) _⦋0⦌) : Prop :=
  (∃ e : SSet.Edge A ((evalDisks n V).app _ F), SSet.IsEquivalenceEdge_o e) ∧
    ∀ (M : Type) [TopologicalSpace M] (hM : IsFinitaryManifold n M),
      SSet.IsColimitCocone_o ((SSet.coconeSpace_o.map _ (manifoldValue F)).app _
        (diskUnionsOver.cocone M hM))

variable (n V)

/-- The `∞`-category of homology theories for topological `n`-manifolds, which carry neither
framing nor orientation: the full simplicial subset of symmetric monoidal functors on manifolds on
those satisfying excision.


-/
noncomputable def HomologyTheory : (ManifoldFunctor n V).Subcomplex :=
  (ManifoldFunctor n V).fullSubcomplex_o SatisfiesExcision

end Canon
