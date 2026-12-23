import Canon.Lemmas.SingularHomology.ChainModule
import Canon.Models.SingularCohomologySequence
import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.ContinuousMap.Sigma

/-!
# Singular cohomology of a disjoint union

For a module `N` of coefficients, the singular cohomology of `Σ j, Y j` is the product of the
singular cohomology modules of the `Y j`. This is `SingularCohomology.additive`.

The argument has three steps.

* Standard simplices are connected, so a singular simplex of `Σ j, Y j` is the same thing as an
  index `j` together with a singular simplex of `Y j` (`SingularCohomology.sigmaSimplexEquiv`).
* Cochains are functions on simplices. Hence in each degree the cochain module of the union is the
  product of the cochain modules of the pieces.
* Products of modules are compatible with cycles and boundaries, so a degreewise product of
  complexes is also a product on homology (`SingularCohomology.bijective_homologyMap_pi`).
-/

universe u

noncomputable section

open CategoryTheory Limits AlgebraicTopology
open Simplicial Opposite TopPair SingularExcision

namespace SingularCohomology

section Elements

variable {S : Type u} [CommRing S]

/-- If `p ≫ q = r` for module maps, then `q (p a) = r a` for every element `a`. -/
theorem comp_eq_apply {U V W : ModuleCat.{u} S}
    {p : U ⟶ V} {q : V ⟶ W} {r : U ⟶ W}
    (hr : p ≫ q = r) (a : U) : q.hom (p.hom a) = r.hom a :=
  calc q.hom (p.hom a) = (p ≫ q).hom a := (ModuleCat.comp_apply p q a).symm
    _ = r.hom a := congrArg (fun t : U ⟶ W => t.hom a) hr

/-- The two ways around a commutative square of module maps agree on every element. -/
theorem square_apply {U V V' W : ModuleCat.{u} S}
    {p : U ⟶ V} {q : V ⟶ W} {p' : U ⟶ V'} {q' : V' ⟶ W}
    (hs : p ≫ q = p' ≫ q') (a : U) : q.hom (p.hom a) = q'.hom (p'.hom a) :=
  (comp_eq_apply hs a).trans (comp_eq_apply (rfl : p' ≫ q' = p' ≫ q') a).symm

variable {κ : Type*} {c : ComplexShape κ}

/-- An element killed by the differential lifts to the module of cycles. -/
theorem exists_cycle (C : HomologicalComplex (ModuleCat.{u} S) c) (k : κ)
    (a : C.X k) (ha : (C.d k (c.next k)).hom a = 0) :
    ∃ y : C.cycles k, (C.iCycles k).hom y = a :=
  ⟨C.cyclesMk a (c.next k) rfl ha, C.i_cyclesMk a (c.next k) rfl ha⟩

/-- A cycle whose homology class vanishes is hit by the differential. -/
theorem exists_toCycles (C : HomologicalComplex (ModuleCat.{u} S) c) (k : κ)
    (y : C.cycles k) (hy : (C.homologyπ k).hom y = 0) :
    ∃ b : C.X (c.prev k), (C.toCycles (c.prev k) k).hom b = y :=
  (C.exists_toCycles_eq_of_homologyπ_eq_zero (c.prev k) k rfl y hy).imp fun _ hb => hb

end Elements

section Product

variable {S : Type u} [CommRing S]
  {κ : Type*} {c : ComplexShape κ} {J : Type*}
  {K : HomologicalComplex (ModuleCat.{u} S) c} {L : J → HomologicalComplex (ModuleCat.{u} S) c}
  (r : ∀ j, K ⟶ L j)

/-- Suppose the maps `r j` exhibit `K` as the degreewise product of the complexes `L j`. Then the
cycles of `K` are the product of the cycles of the `L j`. -/
theorem bijective_cyclesMap_pi
    (hr : ∀ d, Function.Bijective fun (a : K.X d) (j : J) => ((r j).f d).hom a)
    (k : κ) :
    Function.Bijective fun (y : K.cycles k) (j : J) =>
      (HomologicalComplex.cyclesMap (r j) k).hom y := by
  have cancel (C : HomologicalComplex (ModuleCat.{u} S) c) {y y' : C.cycles k}
      (h : (C.iCycles k).hom y = (C.iCycles k).hom y') : y = y' :=
    (ModuleCat.mono_iff_injective (C.iCycles k)).mp inferInstance h
  have sq (j : J) (y : K.cycles k) :
      ((r j).f k).hom ((K.iCycles k).hom y) =
        ((L j).iCycles k).hom ((HomologicalComplex.cyclesMap (r j) k).hom y) :=
    (square_apply (HomologicalComplex.cyclesMap_i (r j) k) y).symm
  refine ⟨fun y y' hy => cancel K ((hr k).injective (funext fun j => ?_)), fun t => ?_⟩
  · exact (sq j y).trans
      ((congrArg (fun s => ((L j).iCycles k).hom s) (congrFun hy j)).trans (sq j y').symm)
  · obtain ⟨a, ha⟩ := (hr k).surjective fun j => ((L j).iCycles k).hom (t j)
    have coord (j : J) : ((r j).f k).hom a = ((L j).iCycles k).hom (t j) := congrFun ha j
    -- the differential of `a` vanishes because each of its components does
    have closed : (K.d k (c.next k)).hom a = 0 := by
      refine (hr (c.next k)).injective (funext fun j => ?_)
      have h₁ := square_apply ((r j).comm k (c.next k)) a
      have h₂ : ((L j).d k (c.next k)).hom (((L j).iCycles k).hom (t j)) = 0 :=
        comp_eq_apply ((L j).iCycles_d k (c.next k)) (t j)
      exact h₁.symm.trans
        ((congrArg (fun s => ((L j).d k (c.next k)).hom s) (coord j)).trans
          (h₂.trans (map_zero ((r j).f (c.next k)).hom).symm))
    obtain ⟨y, hy⟩ := exists_cycle K k a closed
    refine ⟨y, funext fun j => cancel (L j) ?_⟩
    exact (sq j y).symm.trans
      ((congrArg (fun s => ((r j).f k).hom s) hy).trans (coord j))

/-- Suppose the maps `r j` exhibit `K` as the degreewise product of the complexes `L j`. Then the
homology of `K` is the product of the homology modules of the `L j`. -/
theorem bijective_homologyMap_pi
    (hr : ∀ d, Function.Bijective fun (a : K.X d) (j : J) => ((r j).f d).hom a)
    (k : κ) :
    Function.Bijective fun (x : K.homology k) (j : J) =>
      (HomologicalComplex.homologyMap (r j) k).hom x := by
  have cyc := bijective_cyclesMap_pi r hr k
  have natural (j : J) (y : K.cycles k) :
      ((L j).homologyπ k).hom ((HomologicalComplex.cyclesMap (r j) k).hom y) =
        (HomologicalComplex.homologyMap (r j) k).hom ((K.homologyπ k).hom y) :=
    (square_apply (HomologicalComplex.homologyπ_naturality (r j) k) y).symm
  have boundary (j : J) :
      K.toCycles (c.prev k) k ≫ HomologicalComplex.cyclesMap (r j) k =
        (r j).f (c.prev k) ≫ (L j).toCycles (c.prev k) k :=
    (cancel_mono ((L j).iCycles k)).1 (by simp)
  refine ⟨fun x x' hx => ?_, fun t => ?_⟩
  · -- a cycle representing the difference is a boundary
    obtain ⟨y, hy⟩ := K.homologyπ_surjective_of_moduleCat k (x - x')
    have vanish (j : J) :
        ((L j).homologyπ k).hom ((HomologicalComplex.cyclesMap (r j) k).hom y) = 0 :=
      (natural j y).trans
        ((congrArg (fun s => (HomologicalComplex.homologyMap (r j) k).hom s) hy).trans
          ((map_sub (HomologicalComplex.homologyMap (r j) k).hom x x').trans
            (sub_eq_zero.2 (congrFun hx j))))
    choose b hb using fun j => exists_toCycles (L j) k _ (vanish j)
    obtain ⟨a, ha⟩ := (hr (c.prev k)).surjective b
    have hay : (K.toCycles (c.prev k) k).hom a = y :=
      cyc.injective (funext fun j => (square_apply (boundary j) a).trans
        ((congrArg (fun s => ((L j).toCycles (c.prev k) k).hom s) (congrFun ha j)).trans (hb j)))
    have h₀ : (K.homologyπ k).hom ((K.toCycles (c.prev k) k).hom a) = 0 :=
      comp_eq_apply (K.toCycles_comp_homologyπ (c.prev k) k) a
    have h₁ : (K.homologyπ k).hom y = 0 :=
      (congrArg (fun s => (K.homologyπ k).hom s) hay).symm.trans h₀
    exact sub_eq_zero.1 (hy.symm.trans h₁)
  · choose y hy using fun j => (L j).homologyπ_surjective_of_moduleCat k (t j)
    obtain ⟨z, hz⟩ := cyc.surjective y
    exact ⟨(K.homologyπ k).hom z, funext fun j => (natural j z).symm.trans
      ((congrArg (fun s => ((L j).homologyπ k).hom s) (congrFun hz j)).trans (hy j))⟩

end Product

section Sigma

variable {J : Type u} (Y : J → TopCat.{u})

/-- A singular simplex of `Σ j, Y j` amounts to an index `j` and a singular simplex of `Y j`,
because the standard simplex is connected and so maps into a single summand. -/
def sigmaSimplexEquiv (d : ℕ) :
    (Σ j, (TopCat.toSSet.obj (Y j)) _⦋d⦌) ≃ (TopCat.toSSet.obj (TopCat.of (Σ j, Y j))) _⦋d⦌ :=
  haveI conn : ConnectedSpace (stdSimplex ℝ (Fin (d + 1))) := Subtype.connectedSpace
    ((convex_stdSimplex ℝ (Fin (d + 1))).isConnected
      ⟨_, (stdSimplex.vertex 0).2⟩)
  (Equiv.sigmaCongrRight fun j => (Y j).toSSetObjEquiv (op ⦋d⦌)).trans
    ((ContinuousMap.sigmaCodHomeomorph _ fun j => (Y j : Type u)).toEquiv.symm.trans
      ((TopCat.of (Σ j, Y j)).toSSetObjEquiv (op ⦋d⦌)).symm)

/-- The equivalence `sigmaSimplexEquiv` sends a simplex of `Y j` to its image under the inclusion
of `Y j` in the disjoint union. -/
theorem sigmaSimplexEquiv_apply (d : ℕ)
    (s : Σ j, (TopCat.toSSet.obj (Y j)) _⦋d⦌) :
    sigmaSimplexEquiv Y d s =
      (TopCat.toSSet.map (TopCat.sigmaι Y s.1)).app _ s.2 := by
  refine Equiv.injective ((TopCat.of (Σ j, Y j)).toSSetObjEquiv (op ⦋d⦌)) ?_
  exact Equiv.apply_symm_apply _ _

/-- Any singular simplex of the disjoint union is the image of a simplex of some summand. -/
theorem exists_simplex_sigma (d : ℕ)
    (s : (TopCat.toSSet.obj (TopCat.of (Σ j, Y j))) _⦋d⦌) :
    ∃ (j : J) (t : (TopCat.toSSet.obj (Y j)) _⦋d⦌),
      (TopCat.toSSet.map (TopCat.sigmaι Y j)).app _ t = s := by
  obtain ⟨⟨j, t⟩, h⟩ := (sigmaSimplexEquiv Y d).surjective s
  exact ⟨j, t, (sigmaSimplexEquiv_apply Y d ⟨j, t⟩).symm.trans h⟩

/-- Two simplices of summands with the same image in the disjoint union have the same index and
are equal. -/
theorem simplex_sigma_unique {d : ℕ} {j j' : J}
    (s : (TopCat.toSSet.obj (Y j)) _⦋d⦌) (s' : (TopCat.toSSet.obj (Y j')) _⦋d⦌)
    (hs : (TopCat.toSSet.map (TopCat.sigmaι Y j)).app _ s =
      (TopCat.toSSet.map (TopCat.sigmaι Y j')).app _ s') :
    (⟨j, s⟩ : Σ l, (TopCat.toSSet.obj (Y l)) _⦋d⦌) = ⟨j', s'⟩ := by
  refine Equiv.injective (sigmaSimplexEquiv Y d) ?_
  calc sigmaSimplexEquiv Y d ⟨j, s⟩
      = (TopCat.toSSet.map (TopCat.sigmaι Y j)).app _ s := sigmaSimplexEquiv_apply Y d ⟨j, s⟩
    _ = (TopCat.toSSet.map (TopCat.sigmaι Y j')).app _ s' := hs
    _ = sigmaSimplexEquiv Y d ⟨j', s'⟩ := (sigmaSimplexEquiv_apply Y d ⟨j', s'⟩).symm

variable (S : Type u) [CommRing S]
variable (N : ModuleCat.{u} S)

/-- Giving a module map from the `d`-chains to `N` is the same as giving its values on the
`d`-simplices, freely chosen. -/
theorem bijective_ιChainComplex_comp (Z : SSet.{u}) (d : ℕ) :
    Function.Bijective
      fun (φ : (Z.chainComplex (ModuleCat.of S S)).X d ⟶ N) (s : Z _⦋d⦌) =>
        Z.ιChainComplex s ≫ φ := by
  refine ⟨fun φ ψ h => SSet.chainComplex_hom_ext fun s => congrFun h s, fun v => ?_⟩
  exact ⟨Cofan.IsColimit.desc (Z.isColimitChainComplexXCofan (ModuleCat.of S S) d) v,
    funext fun s => Cofan.IsColimit.fac _ v s⟩

/-- Restriction to the summands identifies maps from the chains of a disjoint union to `N` with
families of maps from the chains of the summands to `N`. -/
theorem bijective_chains_sigma (d : ℕ) :
    Function.Bijective fun
        (φ : ((TopCat.singularChainComplex S).obj (TopCat.of (Σ j, Y j))).X d ⟶ N) (j : J) =>
      ((TopCat.singularChainComplex S).map (TopCat.sigmaι Y j)).f d ≫ φ := by
  have eval (T : SSet.{u}) := bijective_ιChainComplex_comp S N T d
  -- the value of a restricted map on a simplex of a summand
  have key
      (φ : ((TopCat.toSSet.obj (TopCat.of (Σ i, Y i))).chainComplex (ModuleCat.of S S)).X d ⟶ N)
      (j : J) (t : (TopCat.toSSet.obj (Y j)) _⦋d⦌) :
      ((TopCat.toSSet.obj (Y j)).ιChainComplex t : ModuleCat.of S S ⟶ _) ≫
          ((TopCat.singularChainComplex S).map (TopCat.sigmaι Y j)).f d ≫ φ =
        (TopCat.toSSet.obj (TopCat.of (Σ i, Y i))).ιChainComplex
          (sigmaSimplexEquiv Y d ⟨j, t⟩) ≫ φ := by
    refine Eq.trans
      (SSet.ι_chainComplexMap_f_assoc _ _ _ _ _ _) ?_
    exact congrArg (fun s : (TopCat.toSSet.obj (TopCat.of (Σ i, Y i))) _⦋d⦌ =>
      (TopCat.toSSet.obj (TopCat.of (Σ i, Y i))).ιChainComplex s ≫ φ)
      (sigmaSimplexEquiv_apply Y d ⟨j, t⟩).symm
  refine ⟨fun φ φ' h => ?_, fun g => ?_⟩
  · refine (eval (TopCat.toSSet.obj (TopCat.of (Σ i, Y i)))).injective (funext fun s => ?_)
    obtain ⟨⟨j, t⟩, rfl⟩ := (sigmaSimplexEquiv Y d).surjective s
    exact (key φ j t).symm.trans ((congrArg
      (fun ψ : ((TopCat.toSSet.obj (Y j)).chainComplex (ModuleCat.of S S)).X d ⟶ N =>
        (TopCat.toSSet.obj (Y j)).ιChainComplex t ≫ ψ) (congrFun h j)).trans (key φ' j t))
  · -- prescribe the values on the simplices of the union, one summand at a time
    let val : (Σ j, (TopCat.toSSet.obj (Y j)) _⦋d⦌) → (ModuleCat.of S S ⟶ N) :=
      fun p => (TopCat.toSSet.obj (Y p.1)).ιChainComplex p.2 ≫ g p.1
    obtain ⟨φ, hφ⟩ := (eval (TopCat.toSSet.obj (TopCat.of (Σ i, Y i)))).surjective
      fun s => val ((sigmaSimplexEquiv Y d).symm s)
    refine ⟨φ, funext fun j =>
      (eval (TopCat.toSSet.obj (Y j))).injective (funext fun t => ?_)⟩
    exact (key φ j t).trans ((congrFun hφ (sigmaSimplexEquiv Y d ⟨j, t⟩)).trans
      (congrArg val ((sigmaSimplexEquiv Y d).symm_apply_apply ⟨j, t⟩)))

/-- The degree `d` part of the comparison between the chains of a space and the chains of the pair
formed by the space and the empty subspace. -/
def absIsoX (Z : TopCat.{u}) (d : ℕ) :
    ((TopCat.singularChainComplex S).obj Z).X d ≅
      ((chainFunctor S).obj (incl.obj Z)).X d :=
  HomologicalComplex.Hom.isoApp (absIso S Z) d

/-- The isomorphisms `absIsoX` commute with the chain maps induced by a continuous map. -/
theorem absIsoX_hom_naturality {Z Z' : TopCat.{u}} (g : Z ⟶ Z') (d : ℕ) :
    (absIsoX S Z d).hom ≫ ((chainFunctor S).map (incl.map g)).f d =
      ((TopCat.singularChainComplex S).map g).f d ≫ (absIsoX S Z' d).hom :=
  HomologicalComplex.congr_hom (absIso_hom_naturality S g) d

/-- The statement of `bijective_chains_sigma` with each space replaced by its pair with the empty
subspace. -/
theorem bijective_chainFunctor_sigma (d : ℕ) :
    Function.Bijective fun
        (φ : ((chainFunctor S).obj (incl.obj (TopCat.of (Σ j, Y j)))).X d ⟶ N) (j : J) =>
      ((chainFunctor S).map (incl.map (TopCat.sigmaι Y j))).f d ≫ φ := by
  have shift (φ : ((chainFunctor S).obj (incl.obj (TopCat.of (Σ i, Y i)))).X d ⟶ N) (j : J) :
      ((TopCat.singularChainComplex S).map (TopCat.sigmaι Y j)).f d ≫
          (absIsoX S (TopCat.of (Σ i, Y i)) d).hom ≫ φ =
        (absIsoX S (Y j) d).hom ≫
          ((chainFunctor S).map (incl.map (TopCat.sigmaι Y j))).f d ≫ φ := by
    rw [← Category.assoc, ← absIsoX_hom_naturality, Category.assoc]
  refine ⟨fun φ φ' h => ?_, fun g => ?_⟩
  · refine (cancel_epi (absIsoX S (TopCat.of (Σ i, Y i)) d).hom).1
      ((bijective_chains_sigma Y S N d).injective (funext fun j => ?_))
    exact (shift φ j).trans
      ((congrArg (fun ψ => (absIsoX S (Y j) d).hom ≫ ψ) (congrFun h j)).trans (shift φ' j).symm)
  · obtain ⟨ψ, hψ⟩ := (bijective_chains_sigma Y S N d).surjective
      fun j => (absIsoX S (Y j) d).hom ≫ g j
    refine ⟨(absIsoX S (TopCat.of (Σ i, Y i)) d).inv ≫ ψ, funext fun j => ?_⟩
    have h := shift ((absIsoX S (TopCat.of (Σ i, Y i)) d).inv ≫ ψ) j
    rw [Iso.hom_inv_id_assoc] at h
    exact (cancel_epi (absIsoX S (Y j) d).hom).1 (h.symm.trans (congrFun hψ j))

/-- A map of pairs acts on cochains by precomposition with its action on chains. -/
theorem cochainFunctor_map_f_apply {A B : TopPair.{u}} (h : A ⟶ B) (d : ℕ)
    (φ : ((chainFunctor S).obj B).X d ⟶ N) :
    (((cochainFunctor S N).map h.op).f d).hom φ =
      ((chainFunctor S).map h).f d ≫ φ :=
  rfl

/-- The `d`-cochains of a disjoint union are the product of the `d`-cochains of its summands. -/
theorem bijective_cochainFunctor_sigma (d : ℕ) :
    Function.Bijective fun
        (φ : ((cochainFunctor S N).obj (op (incl.obj (TopCat.of (Σ j, Y j))))).X d) (j : J) =>
      (((cochainFunctor S N).map (incl.map (TopCat.sigmaι Y j)).op).f d).hom φ :=
  bijective_chainFunctor_sigma Y S N d

/-- In a natural number degree `q`, the homology of the cochain complex of a disjoint union is the
product of the homology modules for the summands. -/
theorem bijective_homologyMap_sigma (q : ℕ) :
    Function.Bijective fun
        (x : ((cochainFunctor S N).obj (op (incl.obj (TopCat.of (Σ j, Y j))))).homology q)
        (j : J) =>
      (HomologicalComplex.homologyMap
        ((cochainFunctor S N).map (incl.map (TopCat.sigmaι Y j)).op) q).hom x :=
  bijective_homologyMap_pi
    (c := (ComplexShape.down ℕ).symm)
    (K := (cochainFunctor S N).obj (op (incl.obj (TopCat.of (Σ i, Y i)))))
    (L := fun i => (cochainFunctor S N).obj (op (incl.obj (Y i))))
    (fun i => (cochainFunctor S N).map (incl.map (TopCat.sigmaι Y i)).op)
    (bijective_cochainFunctor_sigma Y S N) q

/-- Additivity: the cohomology of a disjoint union is the product of the cohomology modules of the
summands, in every integer degree. In negative degrees all the modules are trivial. -/
theorem additive (q : ℤ) :
    Function.Bijective
      fun x : (cohomology S N q).obj (op (incl.obj (TopCat.of (Σ j, Y j)))) => fun j =>
        ((cohomology S N q).map (incl.map (TopCat.sigmaι.{u, u} Y j)).op).hom x :=
  match q with
  | .ofNat d => bijective_homologyMap_sigma Y S N d
  | .negSucc _ =>
    ⟨fun x x' _ => @Subsingleton.elim PUnit _ x x',
      fun t => ⟨PUnit.unit, funext fun i => @Subsingleton.elim PUnit _ _ (t i)⟩⟩

end Sigma

end SingularCohomology
