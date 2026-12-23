import Canon.Lemmas.SSet.Cochain

/-! # The simplicial set of cocycles

`SSet.cocycleSpace A n` is the simplicial set whose `k`-simplices are the `A`-valued `n`-cocycles
of the standard simplex `Δ[k]` (the alternating face map model of an Eilenberg–MacLane space
`K(A, n)`). It represents cocycles: a map `X ⟶ cocycleSpace A n` is the same as an `n`-cocycle of
`X`, namely the pullback of the tautological cocycle `cocycleSpace.gen`. A 0-cocycle of a standard
simplex takes one value on its vertices, so `cocycleSpace A 0` is isomorphic to the constant
simplicial set on `A` (`cocycleSpace.zeroIso`). -/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet

variable (A : Type u) [AddCommGroup A]

/-- The simplicial set of `A`-valued `n`-cocycles: its `k`-simplices are the functions on the
`n`-simplices of `Δ[k]` whose coboundary vanishes, and a map `[k'] → [k]` acts by pullback. -/
def cocycleSpace (n : ℕ) : SSet.{u} where
  obj k := (coboundaryHom (A := A) (stdSimplex.obj k.unop) n).ker
  map θ := TypeCat.ofHom fun c => ⟨pullCochain (stdSimplex.map θ.unop) c.1, by
    have h := c.2
    rw [AddMonoidHom.mem_ker, coboundaryHom_apply] at h ⊢
    rw [coboundary_pullCochain, h]
    rfl⟩
  map_id k := by
    refine ConcreteCategory.hom_ext _ _ fun c => Subtype.ext ?_
    change pullCochain (stdSimplex.map (𝟙 k.unop)) c.1 = c.1
    rw [CategoryTheory.Functor.map_id SSet.stdSimplex.{u} k.unop]
    rfl
  map_comp θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun c => Subtype.ext ?_
    change pullCochain (stdSimplex.map (θ'.unop ≫ θ.unop)) c.1 =
      pullCochain (stdSimplex.map θ'.unop) (pullCochain (stdSimplex.map θ.unop) c.1)
    rw [CategoryTheory.Functor.map_comp SSet.stdSimplex.{u}]
    rfl

namespace cocycleSpace

variable {A}
variable {n : ℕ}

instance (k : SimplexCategoryᵒᵖ) : AddCommGroup ((cocycleSpace A n).obj k) :=
  inferInstanceAs (AddCommGroup (coboundaryHom (A := A) (stdSimplex.obj k.unop) n).ker)

/-- The structure maps of `cocycleSpace A n` are additive. -/
theorem map_add {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (c c' : (cocycleSpace A n).obj k) :
    (cocycleSpace A n).map θ (c + c') = (cocycleSpace A n).map θ c + (cocycleSpace A n).map θ c' :=
  rfl

/-- The tautological cocycle of `cocycleSpace A n`: the value of a cocycle of `Δ[n]` on the
nondegenerate `n`-simplex. -/
def gen : (cocycleSpace A n) _⦋n⦌ → A :=
  fun c => c.1 (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))

/-- The tautological cocycle on a face of a simplex of `cocycleSpace A n` is the value of that
simplex, a cocycle of `Δ[k]`, on the face. -/
theorem gen_map {k : SimplexCategoryᵒᵖ} (c : (cocycleSpace A n).obj k) (φ : ⦋n⦌ ⟶ k.unop) :
    gen ((cocycleSpace A n).map φ.op c) = c.1 (stdSimplex.objEquiv.symm φ) := by
  change c.1 ((stdSimplex.map φ).app _ (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))) = _
  rw [← stdSimplex.objEquiv_symm_comp, Category.id_comp]

/-- The tautological cocycle is a cocycle. -/
theorem coboundary_gen : coboundary (gen (A := A) (n := n)) = 0 := by
  funext c
  have h := c.2
  rw [AddMonoidHom.mem_ker, coboundaryHom_apply] at h
  have h' := congrFun h (stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌))
  rw [Pi.zero_apply] at h' ⊢
  rw [← h']
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 2

/-- The map to `cocycleSpace A n` classifying a cocycle. -/
def lift {X : SSet.{u}} (c : X _⦋n⦌ → A) (hc : coboundary c = 0) : X ⟶ cocycleSpace A n where
  app k := TypeCat.ofHom fun x => ⟨pullCochain (yonedaEquiv.symm x) c, by
    rw [AddMonoidHom.mem_ker, coboundaryHom_apply, coboundary_pullCochain, hc]
    rfl⟩
  naturality k k' θ := by
    ext x
    apply Subtype.ext
    change pullCochain (yonedaEquiv.symm (X.map θ x)) c =
      pullCochain (stdSimplex.map θ.unop) (pullCochain (yonedaEquiv.symm x) c)
    rw [← pullCochain_comp, yonedaEquiv_symm_naturality_left]
    rfl

/-- The map classifying a cocycle pulls the tautological cocycle back to it. -/
theorem pullCochain_lift {X : SSet.{u}} (c : X _⦋n⦌ → A) (hc : coboundary c = 0) :
    pullCochain (lift c hc) gen = c := by
  funext x
  change c ((yonedaEquiv.symm x).app _ (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))) = c x
  rw [yonedaEquiv_symm_app_objEquiv_symm]
  simp

/-- The pullback of the tautological cocycle along any map is a cocycle. -/
theorem coboundary_pullCochain_gen {X : SSet.{u}} (f : X ⟶ cocycleSpace A n) :
    coboundary (pullCochain f gen) = 0 := by
  rw [coboundary_pullCochain, coboundary_gen]
  rfl

/-- Two maps to `cocycleSpace A n` with the same cocycle are equal. -/
theorem hom_ext {X : SSet.{u}} {f g : X ⟶ cocycleSpace A n}
    (h : pullCochain f gen = pullCochain g gen) : f = g := by
  ext k x
  apply Subtype.ext
  funext θ
  obtain ⟨φ, rfl⟩ := stdSimplex.objEquiv.symm.surjective θ
  have hf : (f.app k x).1 (stdSimplex.objEquiv.symm φ) = pullCochain f gen (X.map φ.op x) := by
    rw [← gen_map]
    exact congrArg gen (NatTrans.naturality_apply f φ.op x).symm
  have hg : (g.app k x).1 (stdSimplex.objEquiv.symm φ) = pullCochain g gen (X.map φ.op x) := by
    rw [← gen_map]
    exact congrArg gen (NatTrans.naturality_apply g φ.op x).symm
  exact hf.trans ((congrFun h _).trans hg.symm)

end cocycleSpace

variable {A} in
/-- A 0-cocycle of a standard simplex takes the same value on all vertices: any two vertices are
the faces of an edge. -/
theorem cocycle_zero_apply_eq {m : ℕ} (c : (Δ[m] : SSet.{u}) _⦋0⦌ → A) (hc : coboundary c = 0)
    (v w : (Δ[m] : SSet.{u}) _⦋0⦌) : c v = c w := by
  have key : ∀ i j : Fin (m + 1), i ≤ j →
      c (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋m⦌ i)) =
        c (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋m⦌ j)) := by
    intro i j h
    have e := congrFun hc (stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe i j h))
    change ∑ l : Fin 2, (-1 : ℤ) ^ (l : ℕ) • c ((Δ[m] : SSet.{u}).δ l _) = 0 at e
    have h0 : (Δ[m] : SSet.{u}).δ 0 (stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe i j h)) =
        stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋m⦌ j) := by
      refine stdSimplex.ext _ _ fun x => ?_
      fin_cases x
      rfl
    have h1 : (Δ[m] : SSet.{u}).δ 1 (stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe i j h)) =
        stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋m⦌ i) := by
      refine stdSimplex.ext _ _ fun x => ?_
      fin_cases x
      rfl
    rw [Fin.sum_univ_two, h0, h1] at e
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul] at e
    exact (eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact e)).symm
  have hv : ∀ x : (Δ[m] : SSet.{u}) _⦋0⦌, ∃ i, x =
      stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋m⦌ i) := fun x =>
    ⟨_, (stdSimplex.objEquiv.symm_apply_apply x).symm.trans
      (congrArg _ (SimplexCategory.eq_const_of_zero _))⟩
  obtain ⟨i, rfl⟩ := hv v
  obtain ⟨j, rfl⟩ := hv w
  rcases le_total i j with h | h
  · exact key i j h
  · exact (key j i h).symm

namespace cocycleSpace

/-- The value of a 0-cocycle at the vertex `0`, as a map from the simplicial set of 0-cocycles to
the constant simplicial set. -/
def toConst : cocycleSpace A 0 ⟶ (Functor.const SimplexCategoryᵒᵖ).obj A where
  app k := TypeCat.ofHom fun c =>
    c.1 (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ k.unop 0))
  naturality k k' θ := by
    ext c
    induction k using Opposite.rec with | _ K => ?_
    induction K using SimplexCategory.rec with | _ m => ?_
    have hc := c.2
    rw [AddMonoidHom.mem_ker, coboundaryHom_apply] at hc
    exact cocycle_zero_apply_eq c.1 hc _ _

/-- The constant cocycles, as a map from the constant simplicial set to the simplicial set of
0-cocycles. -/
def ofConst : (Functor.const SimplexCategoryᵒᵖ).obj A ⟶ cocycleSpace A 0 :=
  lift (fun a => a) (by
    have h : ∀ a : A, ∑ l : Fin 2, (-1 : ℤ) ^ (l : ℕ) • a = 0 := fun a => by
      simp [Fin.sum_univ_two]
    exact funext fun y => h y)

/-- The simplicial set of 0-cocycles is the constant simplicial set. -/
def zeroIso : cocycleSpace A 0 ≅ (Functor.const SimplexCategoryᵒᵖ).obj A where
  hom := toConst A
  inv := ofConst A
  hom_inv_id := by
    refine hom_ext ?_
    rw [pullCochain_comp, ofConst, pullCochain_lift]
    funext c
    change c.1 (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)) = _
    rw [SimplexCategory.const_eq_id]
    rfl
  inv_hom_id := by
    ext k a
    rfl

end cocycleSpace

end SSet
