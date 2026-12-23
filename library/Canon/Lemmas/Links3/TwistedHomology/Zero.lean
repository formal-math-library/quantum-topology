/-
The homology with twisted coefficients in degree zero.
-/
import Canon.Lemmas.Links3.TwistedHomology.Chain
import Canon.Lemmas.TwistedAlexander.LiftedTriangle

/-!
# Homology with twisted coefficients in degree zero

Let a group `G` act on a simplicial set `L` and let `A` be a representation of `G`.

* `Published3.TwistedHomology.zeroClass K x` is the class in `H_0(K)` of a chain `x` of degree zero
  of a complex `K`.
* `Published3.TwistedHomology.vertexClass A v a` is the class of `v ⊗ a` for a vertex `v` of `L`.
  If edges join `v` to all vertices of `L`, this gives an isomorphism from the coinvariants of `A`
  to the homology of degree zero (`coinvariantsEquiv`).
* Edges join the base point of the universal cover of a space to all its points
  (`exists_edge_liftedBasePoint`).
-/

universe u

open CategoryTheory Opposite Simplicial AlgebraicTopology

noncomputable section

namespace Published3.TwistedHomology

section Complex

variable {k : Type u} [CommRing k] (K : ChainComplex (ModuleCat.{u} k) ℕ)

/-- The class in the homology of degree zero of a chain of degree zero. -/
def zeroClass : K.X 0 →ₗ[k] K.homology 0 :=
  (K.pOpcycles 0 ≫ K.isoHomologyι₀.inv).hom

/-- Every class of degree zero is the class of a chain. -/
theorem zeroClass_surjective : Function.Surjective (zeroClass K) :=
  (ModuleCat.epi_iff_surjective _).1 (inferInstance : Epi (K.pOpcycles 0 ≫ K.isoHomologyι₀.inv))

/-- The class of a chain of degree zero vanishes if and only if the chain is a boundary. -/
theorem zeroClass_eq_zero_iff (x : K.X 0) : zeroClass K x = 0 ↔ ∃ y, K.d 1 0 y = x := by
  have h : (ShortComplex.mk (K.d 1 0) (K.pOpcycles 0) (K.d_pOpcycles 1 0)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (K.opcyclesIsCokernel 1 0 (by simp))
  have hi : Function.Injective K.isoHomologyι₀.inv :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  refine ⟨fun hx => (ShortComplex.moduleCat_exact_iff _).1 h x (hi (hx.trans (map_zero _).symm)),
    ?_⟩
  rintro ⟨y, rfl⟩
  exact (congrArg K.isoHomologyι₀.inv (ConcreteCategory.congr_hom (K.d_pOpcycles 1 0) y)).trans
    (map_zero _)

/-- A map of complexes sends the class of a chain of degree zero to the class of its image. -/
theorem homologyMap_zeroClass {K L : ChainComplex (ModuleCat.{u} k) ℕ} (f : K ⟶ L) (x : K.X 0) :
    (HomologicalComplex.homologyMap f 0).hom (zeroClass K x) = zeroClass L (f.f 0 x) := by
  have h : (K.pOpcycles 0 ≫ K.isoHomologyι₀.inv) ≫ HomologicalComplex.homologyMap f 0 =
      f.f 0 ≫ L.pOpcycles 0 ≫ L.isoHomologyι₀.inv := by
    rw [Category.assoc, ChainComplex.isoHomologyι₀_inv_naturality,
      HomologicalComplex.p_opcyclesMap_assoc]
  exact ConcreteCategory.congr_hom h x

end Complex

section Vertex

variable {k G : Type u} [CommRing k] [Group G] (A : Rep.{u} k G)
  {L : SimplicialObject (Action (Type u) G)}

/-- The class of `v ⊗ a` in the homology of degree zero, for a vertex `v` of `L`. -/
def vertexClass (v : (L.obj (op ⦋0⦌)).V) : A.V →ₗ[k] (twistedChains A L).homology 0 :=
  (zeroClass (twistedChains A L)).comp (twistedChain A L 0 v)

/-- The end points of an edge have the same class. -/
theorem vertexClass_eq_of_edge (e : (L.obj (op ⦋1⦌)).V) (a : A.V) :
    vertexClass A ((L.δ 0).hom e) a = vertexClass A ((L.δ 1).hom e) a := by
  refine sub_eq_zero.1 ((map_sub (zeroClass (twistedChains A L)) _ _).symm.trans
    ((zeroClass_eq_zero_iff _ _).2 ⟨twistedChain A L 1 e a, (d_twistedChain 0 e a).trans ?_⟩))
  rw [Fin.sum_univ_two, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
    ← sub_eq_add_neg]

/-- The class of `g v ⊗ g a` is the class of `v ⊗ a`. -/
theorem vertexClass_smul (g : G) (v : (L.obj (op ⦋0⦌)).V) (a : A.V) :
    vertexClass A ((L.obj (op ⦋0⦌)).ρ g v) (A.ρ g a) = vertexClass A v a :=
  congrArg (zeroClass (twistedChains A L)) (twistedChain_smul g v a)

variable {v : (L.obj (op ⦋0⦌)).V}
  (hv : ∀ w : (L.obj (op ⦋0⦌)).V, ∃ e : (L.obj (op ⦋1⦌)).V, (L.δ 1).hom e = v ∧ (L.δ 0).hom e = w)

include hv

/-- If edges join `v` to all vertices, then every vertex has the same class as `v`. -/
theorem vertexClass_eq (w : (L.obj (op ⦋0⦌)).V) (a : A.V) :
    vertexClass A w a = vertexClass A v a := by
  obtain ⟨e, rfl, rfl⟩ := hv w
  exact vertexClass_eq_of_edge A e a

/-- If edges join `v` to all vertices, then the class of `v ⊗ a` depends only on the class of `a` in
the coinvariants. -/
theorem vertexClass_comp (g : G) : vertexClass A v ∘ₗ A.ρ g = vertexClass A v :=
  LinearMap.ext fun a => (vertexClass_eq A hv _ _).symm.trans (vertexClass_smul A g v a)

/-- If edges join `v` to all vertices, then every class of degree zero is the class of `v ⊗ a` for
some `a`. -/
theorem vertexClass_surjective : Function.Surjective (vertexClass A v) := by
  rw [← LinearMap.range_eq_top, eq_top_iff]
  rintro x -
  obtain ⟨c, rfl⟩ := zeroClass_surjective _ x
  have h : (Submodule.mkQ (LinearMap.range (vertexClass A v))).comp
      (zeroClass (twistedChains A L)) = 0 :=
    twistedChains_lhom_ext fun w a => (Submodule.Quotient.mk_eq_zero _).2
      ⟨a, (vertexClass_eq A hv w a).symm⟩
  exact (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun h c)

omit hv in
/-- If the class of `v ⊗ a` vanishes, then so does the class of `a` in the coinvariants. -/
theorem mk_eq_zero_of_vertexClass_eq_zero {a : A.V} (h : vertexClass A v a = 0) :
    Representation.Coinvariants.mk A.ρ a = 0 := by
  let p : (twistedChains A L).X 0 →ₗ[k] A.ρ.Coinvariants :=
    twistedChainsLift (fun _ => Representation.Coinvariants.mk A.ρ)
      fun g _ b => Representation.Coinvariants.mk_self_apply A.ρ g b
  obtain ⟨y, hy⟩ := (zeroClass_eq_zero_iff _ _).1 h
  have hp : p.comp ((twistedChains A L).d 1 0).hom = 0 := twistedChains_lhom_ext fun e b => by
    refine (congrArg p (d_twistedChain 0 e b)).trans ?_
    rw [Fin.sum_univ_two, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
      ← sub_eq_add_neg, map_sub, twistedChainsLift_twistedChain, twistedChainsLift_twistedChain,
      sub_self]
    rfl
  exact (twistedChainsLift_twistedChain _ _ v a).symm.trans
    ((congrArg p hy).symm.trans (LinearMap.congr_fun hp y))

/-- If edges join the vertex `v` to all vertices, the map that sends the class of `a` to the class
of `v ⊗ a` is an isomorphism from the coinvariants to the homology of degree zero. -/
def coinvariantsEquiv : A.ρ.Coinvariants ≃ₗ[k] (twistedChains A L).homology 0 :=
  LinearEquiv.ofBijective
    (Representation.Coinvariants.lift A.ρ (vertexClass A v) (vertexClass_comp A hv))
    ⟨(injective_iff_map_eq_zero _).2 fun x => by
        induction x using Representation.Coinvariants.induction_on with | h a =>
        exact mk_eq_zero_of_vertexClass_eq_zero A,
      fun x => (vertexClass_surjective A hv x).elim fun a ha =>
        ⟨Representation.Coinvariants.mk A.ρ a, ha⟩⟩

end Vertex

section Space

variable (X : Type u) [TopologicalSpace X] (x₀ : X)

/-- The base point of the universal cover of `(X, x₀)`, as a singular simplex. -/
def liftedBasePoint : ((liftedSimplicesAction X x₀).obj (op ⦋0⦌)).V :=
  LiftedSimplex.ofPoint x₀ (Path.Homotopic.Quotient.refl x₀)

/-- Edges join the base point of the universal cover to all its points. -/
theorem exists_edge_liftedBasePoint (w : ((liftedSimplicesAction X x₀).obj (op ⦋0⦌)).V) :
    ∃ e : ((liftedSimplicesAction X x₀).obj (op ⦋1⦌)).V,
      ((liftedSimplicesAction X x₀).δ 1).hom e = liftedBasePoint X x₀ ∧
        ((liftedSimplicesAction X x₀).δ 0).hom e = w := by
  obtain ⟨y, c, rfl⟩ := LiftedSimplex.exists_eq_ofPoint (x₀ := x₀) w
  induction c using Path.Homotopic.Quotient.ind with | mk α =>
  exact ⟨LiftedSimplex.ofPath (Path.Homotopic.Quotient.refl x₀) α, LiftedSimplex.δ_one_ofPath _ _,
    (LiftedSimplex.δ_zero_ofPath _ _).trans
      (congrArg (LiftedSimplex.ofPoint y) (Path.Homotopic.Quotient.refl_trans _))⟩

end Space

end Published3.TwistedHomology

end
