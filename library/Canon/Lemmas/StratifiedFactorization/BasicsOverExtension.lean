/-
Extending maps out of the basics over a simplicial set of singular manifolds.
-/
import Canon.AlgebraicTopology.FactorizationHomology.Conical
import Canon.Lemmas.InfinityCat.RightAnodyne
import Canon.Lemmas.InfinityCat.SubcomplexGlue

/-!
# Extension along the basics over a subset

The basics over a map `σ : A ⟶ Snglr` depend covariantly on `A`: when singular manifolds form an
`∞`-category, a basic over the source of an edge of `A` is pushed to one over its target by
composition.  For `A = Z ⊗ Δ[1]` this deforms the basics over `σ` onto those over the end `1`,
keeping the basic fixed, so that a map to a right fibration over `Bsc` extends from the basics
over `(Y ⊗ Δ[1]) ∪ (Z ⊗ {1})` to all of them.

## Main definitions and results

* `BManifold.basicsOver.base`, `BManifold.basicsOver.homotopy`, `BManifold.basicsOver.pack`:
  maps into the basics over `σ` in their three components.
* `BManifold.basicsOver.comap`: a map of bases induces one of basics over them.
* `BManifold.basicsOver.exists_extension`: the extension.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet Topology
  InfinityCat

noncomputable section

namespace BManifold.basicsOver

variable {A A' K : SSet.{1}} (σ : A ⟶ snglrNerve)

/-- The simplex of `A` of a simplex of basics over `σ`. -/
def base : basicsOver σ ⟶ A where
  app _ := ↾fun x => yonedaEquiv (Subtype.val x).2.1
  naturality _ _ θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact (yonedaEquiv_naturality θ.unop (Subtype.val x).2.1).symm

/-- The homotopy of a simplex of basics over `σ` from the basic to the manifold, as a map. -/
def homotopy : basicsOver σ ⊗ Δ[1] ⟶ snglrNerve where
  app m := ↾fun q => (Subtype.val q.1).2.2.app m
    ((stdSimplex.objEquiv.symm (𝟙 m.unop), q.2) : (SSet.stdSimplex.obj m.unop ⊗ Δ[1]).obj m)
  naturality m l θ := by
    refine ConcreteCategory.hom_ext _ _ fun q => ?_
    refine Eq.trans ?_ (NatTrans.naturality_apply (Subtype.val q.1).2.2 θ
      ((stdSimplex.objEquiv.symm (𝟙 m.unop), q.2) : (SSet.stdSimplex.obj m.unop ⊗ Δ[1]).obj m))
    change (Subtype.val q.1).2.2.app l ((stdSimplex.objEquiv.symm (𝟙 _ ≫ θ.unop),
          (Δ[1] : SSet.{1}).map θ q.2) : (SSet.stdSimplex.obj m.unop ⊗ Δ[1]).obj l) =
      (Subtype.val q.1).2.2.app l ((stdSimplex.objEquiv.symm (θ.unop ≫ 𝟙 _),
          (Δ[1] : SSet.{1}).map θ q.2) : (SSet.stdSimplex.obj m.unop ⊗ Δ[1]).obj l)
    rw [Category.id_comp, Category.comp_id]

/-- The homotopy starts at the basic. -/
theorem ι₀_homotopy : ι₀ ≫ homotopy σ = toBsc σ ≫ bscNerveι := by
  ext m x
  exact ConcreteCategory.congr_hom (congr_app (Subtype.property x).1 m)
    (stdSimplex.objEquiv.symm (𝟙 m.unop))

/-- The homotopy ends at the manifold. -/
theorem ι₁_homotopy : ι₁ ≫ homotopy σ = base σ ≫ σ := by
  ext m x
  exact ConcreteCategory.congr_hom (congr_app (Subtype.property x).2 m)
    (stdSimplex.objEquiv.symm (𝟙 m.unop))

variable {σ}

/-- Two simplices of basics over `σ` are equal when their basics, their simplices of `A` and the
values of their homotopies on all faces agree. -/
theorem ext' {m : SimplexCategoryᵒᵖ} {x y : (basicsOver σ).obj m}
    (h₁ : (toBsc σ).app m x = (toBsc σ).app m y) (h₂ : (base σ).app m x = (base σ).app m y)
    (h₃ : ∀ (l : SimplexCategoryᵒᵖ) (θ : m ⟶ l) (t : (Δ[1] : SSet.{1}).obj l),
      (homotopy σ).app l ((basicsOver σ).map θ x, t) =
        (homotopy σ).app l ((basicsOver σ).map θ y, t)) : x = y := by
  refine Subtype.ext (Prod.ext (yonedaEquiv.injective h₁) (Prod.ext (yonedaEquiv.injective h₂) ?_))
  ext l q
  obtain ⟨u, t⟩ := q
  obtain ⟨f, rfl⟩ := stdSimplex.objEquiv.symm.surjective u
  have h := h₃ l f.op t
  change (Subtype.val x).2.2.app l
      ((stdSimplex.objEquiv.symm (𝟙 _ ≫ f), t) : (SSet.stdSimplex.obj m.unop ⊗ Δ[1]).obj l) =
    (Subtype.val y).2.2.app l
      ((stdSimplex.objEquiv.symm (𝟙 _ ≫ f), t) : (SSet.stdSimplex.obj m.unop ⊗ Δ[1]).obj l) at h
  rwa [Category.id_comp] at h

variable (σ) in
/-- The map to the basics over `σ` with the given three components. -/
def pack (b : K ⟶ bscNerve) (a : K ⟶ A) (H : K ⊗ Δ[1] ⟶ snglrNerve)
    (h₀ : ι₀ ≫ H = b ≫ bscNerveι) (h₁ : ι₁ ≫ H = a ≫ σ) : K ⟶ basicsOver σ where
  app m := ↾fun k => ⟨((yonedaEquiv (n := m.unop)).symm k ≫ b,
    (yonedaEquiv (n := m.unop)).symm k ≫ a,
    ((yonedaEquiv (n := m.unop)).symm k ▷ Δ[1]) ≫ H), by
      constructor
      · rw [ι₀_comp_assoc, h₀, Category.assoc]
      · rw [ι₁_comp_assoc, h₁, Category.assoc]⟩
  naturality m l θ := by
    refine ConcreteCategory.hom_ext _ _ fun k => Subtype.ext ?_
    have e : (yonedaEquiv (n := l.unop)).symm (K.map θ k) =
        SSet.stdSimplex.map θ.unop ≫ (yonedaEquiv (n := m.unop)).symm k :=
      (yonedaEquiv_symm_naturality_left _ _).symm
    change ((yonedaEquiv (n := l.unop)).symm (K.map θ k) ≫ b,
      (yonedaEquiv (n := l.unop)).symm (K.map θ k) ≫ a,
      ((yonedaEquiv (n := l.unop)).symm (K.map θ k) ▷ Δ[1]) ≫ H) = _
    rw [e, Category.assoc, Category.assoc, comp_whiskerRight, Category.assoc]
    rfl

section Pack

variable (b : K ⟶ bscNerve) (a : K ⟶ A) (H : K ⊗ Δ[1] ⟶ snglrNerve)
  (h₀ : ι₀ ≫ H = b ≫ bscNerveι) (h₁ : ι₁ ≫ H = a ≫ σ)

/-- The basic of a packed map. -/
theorem pack_toBsc : pack σ b a H h₀ h₁ ≫ toBsc σ = b := by
  ext m k
  exact (yonedaEquiv_comp _ _).trans (congrArg (b.app m) (Equiv.apply_symm_apply _ k))

/-- The simplex of `A` of a packed map. -/
theorem pack_base : pack σ b a H h₀ h₁ ≫ base σ = a := by
  ext m k
  exact (yonedaEquiv_comp _ _).trans (congrArg (a.app m) (Equiv.apply_symm_apply _ k))

/-- The homotopy of a packed map. -/
theorem homotopy_pack {m : SimplexCategoryᵒᵖ} (k : K.obj m) (t : (Δ[1] : SSet.{1}).obj m) :
    (homotopy σ).app m ((pack σ b a H h₀ h₁).app m k, t) = H.app m (k, t) :=
  congrArg (fun u => H.app m (u, t)) (Equiv.apply_symm_apply (yonedaEquiv (n := m.unop)) k)

/-- A map `j` into the source of a packed map is a section of it when it carries the three
components back to those of the identity. -/
theorem comp_pack_eq_id (j : basicsOver σ ⟶ K) (hb : j ≫ b = toBsc σ) (ha : j ≫ a = base σ)
    (hH : ∀ (l : SimplexCategoryᵒᵖ) (x : (basicsOver σ).obj l) (t : (Δ[1] : SSet.{1}).obj l),
      H.app l (j.app l x, t) = (homotopy σ).app l (x, t)) :
    j ≫ pack σ b a H h₀ h₁ = 𝟙 _ := by
  apply NatTrans.ext
  funext m
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  refine ext' ((ConcreteCategory.congr_hom (congr_app (pack_toBsc b a H h₀ h₁) m) (j.app m x)).trans
      (ConcreteCategory.congr_hom (congr_app hb m) x))
    ((ConcreteCategory.congr_hom (congr_app (pack_base b a H h₀ h₁) m) (j.app m x)).trans
      (ConcreteCategory.congr_hom (congr_app ha m) x)) fun l θ t => ?_
  rw [← NatTrans.naturality_apply (j ≫ pack σ b a H h₀ h₁) θ x]
  exact (homotopy_pack b a H h₀ h₁ (j.app l ((basicsOver σ).map θ x)) t).trans (hH l _ t)

end Pack

/-- The basics over `σ'` map to those over `σ` along a map `f` of bases with `f ≫ σ = σ'`. -/
def comap {σ' : A' ⟶ snglrNerve} (f : A' ⟶ A) (h : f ≫ σ = σ') :
    basicsOver σ' ⟶ basicsOver σ where
  app _ := ↾fun x => ⟨((Subtype.val x).1, (Subtype.val x).2.1 ≫ f, (Subtype.val x).2.2),
    (Subtype.property x).1, (Subtype.property x).2.trans (by rw [Category.assoc, h])⟩
  naturality _ _ _ := by
    refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
    exact congrArg (fun a => (_, a, _)) (Category.assoc _ _ _)

/-- Mapping along `f` acts on the simplices of the base by `f`. -/
theorem comap_base {σ' : A' ⟶ snglrNerve} (f : A' ⟶ A) (h : f ≫ σ = σ') :
    comap f h ≫ base σ = base σ' ≫ f := by
  ext m x
  exact yonedaEquiv_comp _ _

/-- The order map taking the larger of two vertices of an edge. -/
def maxVertex : Fin 2 × Fin 2 →o Fin 2 where
  toFun q := max q.1 q.2
  monotone' _ _ h := max_le_max h.1 h.2

/-- The order map collapsing a square onto a triangle, the side `0` to the vertex `0`. -/
def collapse : Fin 2 × Fin 2 →o Fin 3 where
  toFun q := if q.1 = 0 then 0 else q.2.succ
  monotone' := by
    decide

/-- The two degeneracies of the triangle onto the edge. -/
def toEdge (i : Fin 2) : SimplexCategory.mk 2 ⟶ SimplexCategory.mk 1 :=
  SimplexCategory.σ i.rev

variable {Z : SSet.{1}} (σ : Z ⊗ Δ[1] ⟶ snglrNerve)

/-- A simplex of basics over a cylinder with its point moved towards the end `1`. -/
def move : basicsOver σ ⊗ Δ[1] ⟶ Z ⊗ Δ[1] :=
  lift (fst _ _ ≫ base σ ≫ fst Z _)
    (lift (fst _ _ ≫ base σ ≫ snd Z _) (snd _ _) ≫ mapOfPair maxVertex)

/-- At the time `0` nothing is moved. -/
theorem ι₀_move : ι₀ ≫ move σ = base σ := by
  apply NatTrans.ext
  funext m
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  refine Prod.ext rfl (stdSimplex.objEquiv.injective ?_)
  ext i : 3
  exact max_eq_left (Fin.zero_le _)

/-- At the time `1` all is moved to the end `1`. -/
theorem ι₁_move_mem {m : SimplexCategoryᵒᵖ} (x : (basicsOver σ).obj m) :
    (ι₁ ≫ move σ).app m x ∈ (Subcomplex.range (ι₁ (X := Z))).obj m := by
  refine ⟨((base σ).app m x).1, Prod.ext rfl (stdSimplex.objEquiv.injective ?_)⟩
  ext i : 3
  exact (max_eq_right (Fin.le_last _)).symm

/-- Moving keeps `(Y ⊗ Δ[1]) ∪ (Z ⊗ {1})`. -/
theorem move_mem (Y : Z.Subcomplex) {m : SimplexCategoryᵒᵖ} (x : (basicsOver σ).obj m)
    (e : (Δ[1] : SSet.{1}).obj m)
    (hx : (base σ).app m x ∈ (Y.preimage (fst Z Δ[1]) ⊔ Subcomplex.range ι₁).obj m) :
    (move σ).app m (x, e) ∈ (Y.preimage (fst Z Δ[1]) ⊔ Subcomplex.range ι₁).obj m := by
  obtain hx | ⟨z, hz⟩ := hx
  · exact Or.inl hx
  · refine Or.inr ⟨z, Prod.ext ?_ (stdSimplex.objEquiv.injective ?_)⟩
    · change ((ι₁ (X := Z)).app m z).1 = ((base σ).app m x).1
      rw [hz]
    · ext i : 3
      have h : stdSimplex.objEquiv ((base σ).app m x).2 =
          stdSimplex.objEquiv ((ι₁ (X := Z)).app m z).2 := by rw [hz]
      change (1 : Fin 2) = max ((stdSimplex.objEquiv ((base σ).app m x).2).toOrderHom i) _
      rw [h]
      exact (max_eq_left (Fin.le_last _)).symm

/-- The homotopy of a basic followed by the edge along which it is moved: a family of triangles
with these two sides. -/
theorem exists_triangle [Quasicategory snglrNerve] :
    ∃ F : basicsOver σ ⊗ Δ[2] ⟶ snglrNerve,
      (∀ (d : ℕ) (x : (basicsOver σ) _⦋d⦌) (u : (Δ[2] : SSet.{1}) _⦋d⦌), (∀ i, u i ≠ 2) →
        F.app _ (x, u) = (homotopy σ).app _ (x, (SSet.stdSimplex.map (toEdge 0)).app _ u)) ∧
      ∀ (d : ℕ) (x : (basicsOver σ) _⦋d⦌) (u : (Δ[2] : SSet.{1}) _⦋d⦌), (∀ i, u i ≠ 0) →
        F.app _ (x, u) = σ.app _ ((move σ).app _ (x, (SSet.stdSimplex.map (toEdge 1)).app _ u)) := by
  have h2 : ∀ a : Fin 3, a ≠ 2 → a ∈ ({0, 1} : Finset (Fin 3)) := by decide
  have h0 : ∀ a : Fin 3, a ≠ 0 → a ∈ ({1, 2} : Finset (Fin 3)) := by decide
  obtain ⟨F₀, hF₀, hF₁⟩ := exists_glue
    ((stdSimplex.face {(0 : Fin 3), 1}).preimage (snd (basicsOver σ) Δ[2]))
    ((stdSimplex.face {(1 : Fin 3), 2}).preimage (snd (basicsOver σ) Δ[2]))
    ((⊥ : (basicsOver σ).Subcomplex).unionProd Λ[2, 1]) (fun d u hu => by
      have hu' : u.2 ∈ (Λ[2, 1] : (Δ[2] : SSet.{1}).Subcomplex).obj d :=
        ((Subcomplex.mem_unionProd_iff _ _ u).1 hu).resolve_right fun h => h.elim
      obtain ⟨⟨d⟩⟩ := d
      obtain ⟨j, hj, hu'⟩ := (mem_horn_iff_notMem_range u.2 1).1 hu'
      fin_cases j
      · exact Or.inr ((stdSimplex.mem_face_iff _ u.2).2 fun i => h0 _ fun h => hu' ⟨i, h⟩)
      · exact absurd rfl hj
      · exact Or.inl ((stdSimplex.mem_face_iff _ u.2).2 fun i => h2 _ fun h => hu' ⟨i, h⟩))
    (Subcomplex.ι _ ≫ (basicsOver σ ◁ SSet.stdSimplex.map (toEdge 0)) ≫ homotopy σ)
    (Subcomplex.ι _ ≫ (basicsOver σ ◁ SSet.stdSimplex.map (toEdge 1)) ≫ move σ ≫ σ)
    (fun d u hA hB => by
      obtain ⟨⟨d⟩⟩ := d
      obtain ⟨x, u⟩ := u
      have key : ∀ a : Fin 3, a ∈ ({0, 1} : Finset (Fin 3)) → a ∈ ({1, 2} : Finset (Fin 3)) →
          a = 1 := by decide
      have h : ∀ i, u i = 1 := fun i =>
        key _ ((stdSimplex.mem_face_iff _ u).1 hA i) ((stdSimplex.mem_face_iff _ u).1 hB i)
      have e₀ : (basicsOver σ ◁ SSet.stdSimplex.map (toEdge 0)).app _ (x, u) = ι₁.app _ x := by
        refine Prod.ext rfl (stdSimplex.objEquiv.injective ?_)
        ext i : 3
        exact congrArg (toEdge 0).toOrderHom (h i)
      have e₁ : (basicsOver σ ◁ SSet.stdSimplex.map (toEdge 1)).app _ (x, u) = ι₀.app _ x := by
        refine Prod.ext rfl (stdSimplex.objEquiv.injective ?_)
        ext i : 3
        exact congrArg (toEdge 1).toOrderHom (h i)
      change (homotopy σ).app _ ((basicsOver σ ◁ SSet.stdSimplex.map (toEdge 0)).app _ (x, u)) =
        σ.app _ ((move σ).app _
          ((basicsOver σ ◁ SSet.stdSimplex.map (toEdge 1)).app _ (x, u)))
      rw [e₀, e₁]
      exact (ConcreteCategory.congr_hom (congr_app (ι₁_homotopy σ) _) x).trans
        (congrArg (σ.app _) (ConcreteCategory.congr_hom (congr_app (ι₀_move σ) _) x).symm))
  obtain ⟨F, hF⟩ := exists_inner_extension (innerAnodyneExtensions_unionProd_ι
    (⊥ : (basicsOver σ).Subcomplex) Λ[2, 1]
    (innerAnodyneExtensions.horn_ι (by decide) (by decide))) F₀
  refine ⟨F, fun d x u h => ?_, fun d x u h => ?_⟩
  · have hu : (x, u) ∈ ((⊥ : (basicsOver σ).Subcomplex).unionProd Λ[2, 1]).obj (op ⦋d⦌) :=
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ((mem_horn_iff_notMem_range u 1).2
        ⟨2, by decide, fun ⟨i, hi⟩ => h i hi⟩))
    exact (ConcreteCategory.congr_hom (congr_app hF _) ⟨_, hu⟩).trans
      (hF₀ _ _ hu ((stdSimplex.mem_face_iff _ u).2 fun i => h2 _ (h i)))
  · have hu : (x, u) ∈ ((⊥ : (basicsOver σ).Subcomplex).unionProd Λ[2, 1]).obj (op ⦋d⦌) :=
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ((mem_horn_iff_notMem_range u 1).2
        ⟨0, by decide, fun ⟨i, hi⟩ => h i hi⟩))
    exact (ConcreteCategory.congr_hom (congr_app hF _) ⟨_, hu⟩).trans
      (hF₁ _ _ hu ((stdSimplex.mem_face_iff _ u).2 fun i => h0 _ (h i)))

/-- The order map collapsing a square onto a triangle, as a map of the simplicial sets. -/
def squareToTriangle : (Δ[1] ⊗ Δ[1] : SSet.{1}) ⟶ Δ[2] :=
  mapOfPair collapse

/-- The square of a basic, its homotopy and the edge along which it is moved. -/
theorem exists_square [Quasicategory snglrNerve] :
    ∃ H : (basicsOver σ ⊗ Δ[1]) ⊗ Δ[1] ⟶ snglrNerve,
      ι₀ ≫ H = (fst _ _ ≫ toBsc σ) ≫ bscNerveι ∧ ι₁ ≫ H = move σ ≫ σ ∧
        ∀ (l : SimplexCategoryᵒᵖ) (x : (basicsOver σ).obj l) (t : (Δ[1] : SSet.{1}).obj l),
          H.app l (ι₀.app l x, t) = (homotopy σ).app l (x, t) := by
  obtain ⟨F, hA, hB⟩ := exists_triangle σ
  have hc₀ : ∀ b : Fin 2, collapse (0, b) ≠ 2 ∧ (toEdge 0).toOrderHom (collapse (0, b)) = 0 := by
    decide
  have hc₁ : ∀ b : Fin 2, collapse (1, b) ≠ 0 ∧ (toEdge 1).toOrderHom (collapse (1, b)) = b := by
    decide
  have hc₂ : ∀ a : Fin 2, collapse (a, 0) ≠ 2 ∧ (toEdge 0).toOrderHom (collapse (a, 0)) = a := by
    decide
  refine ⟨lift (fst _ _ ≫ fst _ _) (lift (snd _ _) (fst _ _ ≫ snd _ _) ≫ squareToTriangle) ≫ F,
    ?_, ?_, ?_⟩
  · apply NatTrans.ext
    funext m
    refine ConcreteCategory.hom_ext _ _ fun ⟨x, e⟩ => ?_
    obtain ⟨⟨d⟩⟩ := m
    refine (hA d x _ fun i => (hc₀ (e i)).1).trans ?_
    refine Eq.trans (congrArg (fun t => (homotopy σ).app _ (x, t)) ?_)
      (ConcreteCategory.congr_hom (congr_app (ι₀_homotopy σ) _) x)
    refine stdSimplex.objEquiv.injective ?_
    ext i : 3
    exact (hc₀ (e i)).2
  · apply NatTrans.ext
    funext m
    refine ConcreteCategory.hom_ext _ _ fun ⟨x, e⟩ => ?_
    obtain ⟨⟨d⟩⟩ := m
    refine (hB d x _ fun i => (hc₁ (e i)).1).trans ?_
    refine congrArg (fun t => σ.app _ ((move σ).app _ (x, t))) (stdSimplex.objEquiv.injective ?_)
    ext i : 3
    exact (hc₁ (e i)).2
  · intro l x t
    obtain ⟨⟨d⟩⟩ := l
    refine (hA d x _ fun i => (hc₂ (t i)).1).trans (congrArg (fun t => (homotopy σ).app _ (x, t))
      (stdSimplex.objEquiv.injective ?_))
    ext i : 3
    exact (hc₂ (t i)).2

/-- The basics over a cylinder are pushed to those over its end `1`, with the basic kept. -/
theorem exists_push [Quasicategory snglrNerve] :
    ∃ Φ : basicsOver σ ⊗ Δ[1] ⟶ basicsOver σ, Φ ≫ toBsc σ = fst _ _ ≫ toBsc σ ∧
      Φ ≫ base σ = move σ ∧ ι₀ ≫ Φ = 𝟙 _ := by
  obtain ⟨H, h₀, h₁, h⟩ := exists_square σ
  refine ⟨pack σ (fst _ _ ≫ toBsc σ) (move σ) H h₀ h₁, pack_toBsc _ _ _ _ _,
    pack_base _ _ _ _ _, comp_pack_eq_id _ _ _ _ _ ι₀ ?_ (ι₀_move σ) h⟩
  rw [ι₀_fst_assoc]

/-- Let `σ` be a map of a cylinder on `Z` to singular manifolds, which form an `∞`-category, and
`Y` a simplicial subset of `Z`.  A map to a category of basics over `Bsc` that is defined on the
basics over `(Y ⊗ Δ[1]) ∪ (Z ⊗ {1})` extends to all the basics over `σ`. -/
theorem exists_extension [Quasicategory snglrNerve] {X : SSet.{1}} {q : X ⟶ bscNerve}
    (hq : IsRightFibration q) (Y : Z.Subcomplex)
    (g : ((Y.preimage (fst Z Δ[1]) ⊔ Subcomplex.range ι₁).preimage (base σ) : SSet.{1}) ⟶ X)
    (hg : g ≫ q = Subcomplex.ι _ ≫ toBsc σ) :
    ∃ G : basicsOver σ ⟶ X, G ≫ q = toBsc σ ∧ Subcomplex.ι _ ≫ G = g := by
  suffices key : ∀ PS : (basicsOver σ).Subcomplex,
      PS = (Y.preimage (fst Z Δ[1]) ⊔ Subcomplex.range ι₁).preimage (base σ) →
      ∀ g : (PS : SSet.{1}) ⟶ X, g ≫ q = PS.ι ≫ toBsc σ →
        ∃ G : basicsOver σ ⟶ X, G ≫ q = toBsc σ ∧ PS.ι ≫ G = g from key _ rfl g hg
  clear hg g
  intro PS hPS g hg
  obtain ⟨Φ, hΦb, hΦa, hΦ₀⟩ := exists_push σ
  let ρ : (PS : SSet.{1}) ⊗ Δ[1] ⟶ (PS : SSet.{1}) :=
    Subcomplex.lift ((PS.ι ▷ Δ[1]) ≫ Φ) (by
      rintro m _ ⟨⟨⟨x, hx⟩, e⟩, rfl⟩
      subst hPS
      change (Φ ≫ base σ).app m (x, e) ∈
        (Y.preimage (fst Z Δ[1]) ⊔ Subcomplex.range ι₁).obj m
      rw [hΦa]
      exact move_mem σ Y x e hx)
  let r : basicsOver σ ⟶ (PS : SSet.{1}) := Subcomplex.lift (ι₁ ≫ Φ) (by
    rintro m _ ⟨x, rfl⟩
    subst hPS
    change (Φ ≫ base σ).app m (ι₁.app m x) ∈
      (Y.preimage (fst Z Δ[1]) ⊔ Subcomplex.range ι₁).obj m
    rw [hΦa]
    exact Or.inr (ι₁_move_mem σ x))
  have hρ : ρ ≫ PS.ι = (PS.ι ▷ Δ[1]) ≫ Φ := Subcomplex.lift_ι _ _
  have hr : r ≫ PS.ι = ι₁ ≫ Φ := Subcomplex.lift_ι _ _
  obtain ⟨L, hL, hLu, -⟩ := exists_homotopy_lift hq PS.ι (fst _ _ ≫ toBsc σ) (ρ ≫ g) (r ≫ g)
    (by rw [Category.assoc, hg, reassoc_of% hρ, hΦb])
    (by rw [Category.assoc, hg, reassoc_of% hr, hΦb])
    (by
      rw [← Category.assoc, ← Category.assoc]
      congr 1)
  refine ⟨ι₀ ≫ L, ?_, ?_⟩
  · rw [Category.assoc, hL, ι₀_fst_assoc]
  · have e : ι₀ ≫ ρ = 𝟙 _ := by
      rw [← cancel_mono PS.ι, Category.assoc, hρ, ι₀_comp_assoc, hΦ₀, Category.comp_id,
        Category.id_comp]
    change PS.ι ≫ ι₀ ≫ L = g
    rw [← Category.assoc, ← ι₀_comp, Category.assoc, hLu, ← Category.assoc, e, Category.id_comp]

end BManifold.basicsOver
