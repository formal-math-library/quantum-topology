/-
The arrow module of a separator detects bimodule transformations.
-/
import Canon.Lemmas.FurtherTheory.FusionLoops.DoubleLoops.RegularEnd
import Canon.Lemmas.TensorCat.TC.Rigidity.FirstEnd
import Canon.Lemmas.TensorCat.TC.Rigidity.Transport

/-!
# Arrow modules detect bimodule transformations

Let `X` be a separator of a finite tensor category `C`, and `T` its arrow module, a bimodule
category from `Vect` to `C`.  For right exact bimodule functors `f` and `g` from `M` to `N`, every
natural family of bimodule transformations `n ≫ f ⟶ n ≫ g`, where `n` runs through the category of
bimodule functors from `T` to `M`, comes from exactly one bimodule transformation `f ⟶ g`.

A functor `n` has values `n₀` and `n₁` at the two generators of `T`, joined by an arrow from
`n₁ ⊙ᵣ X` to `n₀`.  So a natural family consists of two natural transformations `a` and `b` with
`a (y ⊙ᵣ X) = b y ⊙ᵣ X`.  As `X` is a separator, `a (y ⊙ᵣ c) = b y ⊙ᵣ c` for every `c`: hence `a`
equals `b` and commutes with the action of `C`.

* `TensorCat.LabelTransport.exists_app_eq_of_leftMul`: natural families over the functors out of the
  regular module category, if they are compatible with its endofunctors.
* `TensorCat.LabelTransport.detectsCells_bimodule`: the arrow module detects bimodule
  transformations.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat FusionFieldTheory
open FusionFieldTheory.Coherence (Pairs)
open HigherFusion.ArrowModule
open FurtherTheory.FusionLoops.HigherFusion (regularUnit)
open scoped MonoidalLeftAction MonoidalRightAction Bicategory
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

noncomputable section

namespace TensorCat.LabelTransport

universe w

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}

/-- Tensoring from the left commutes with the action from the right. -/
@[reducible]
def leftMulRightLinear (c : C.carrier) : (tensorLeft c).RightLinear C.carrier :=
  rightLinearOfLineator (tensorLeft c) (fun x d => (α_ c x d).symm)
    (fun x d d' f => by
      change c ◁ (x ◁ f) ≫ (α_ c x d').inv = (α_ c x d).inv ≫ (c ⊗ x) ◁ f
      simp)
    (fun {x x'} f d => by
      change c ◁ (f ▷ d) ≫ (α_ c x' d).inv = (α_ c x d).inv ≫ (c ◁ f) ▷ d
      simp)
    (fun x d d' => by
      change (α_ c x (d ⊗ d')).inv ≫ (α_ (c ⊗ x) d d').inv =
        c ◁ (α_ x d d').inv ≫ (α_ c (x ⊗ d) d').inv ≫ (α_ c x d).inv ▷ d'
      monoidal)
    (fun x => by
      change (α_ c x (𝟙_ C.carrier)).inv ≫ (ρ_ (c ⊗ x)).hom = c ◁ (ρ_ x).hom
      monoidal)

/-- Tensoring with `c` from the left, as an endofunctor of the regular module category. -/
def leftMul (c : C.carrier) : vectRegular C ⟶ vectRegular C :=
  @homOfRightLinear k _ C (vectRegular C) (vectRegular C) (tensorLeft (C := C.carrier) c)
    (leftMulRightLinear c) (C.tensor_bilinear.1 c)

/-- A morphism `c ⟶ c'` as a transformation. -/
def leftMulMap {c c' : C.carrier} (h : c ⟶ c') : leftMul c ⟶ leftMul c' :=
  ⟨{ app := fun x : C.carrier => show c ⊗ x ⟶ c' ⊗ x from h ▷ x
     naturality := fun (x y : C.carrier) f => whisker_exchange h f },
    isBimoduleTransformation_of_right _ fun (x : C.carrier) d => by
      change (α_ c x d).inv ≫ (h ▷ x) ▷ d = h ▷ (x ⊗ d) ≫ (α_ c' x d).inv
      simp⟩

variable (C) in
/-- Tensoring with the unit is the identity. -/
def leftMulOne : leftMul (𝟙_ C.carrier) ⟶ 𝟙 (vectRegular C) :=
  ⟨{ app := fun x : C.carrier => show 𝟙_ C.carrier ⊗ x ⟶ x from (λ_ x).hom
     naturality := fun (x y : C.carrier) f => leftUnitor_naturality (C := C.carrier) f },
    isBimoduleTransformation_of_right _ fun (x : C.carrier) d => by
      change (α_ (𝟙_ C.carrier) x d).inv ≫ (λ_ x).hom ▷ d = (λ_ (x ⊗ d)).hom ≫ 𝟙 _
      simp⟩

attribute [local instance] rightAction

/-- The arrow of a triple. -/
def arrowTo (X : C.carrier) : fstHom X ≫ leftMul X ⟶ sndHom X :=
  ⟨{ app := fun n : Pairs C.carrier X => show X ⊗ n.left ⟶ n.right from n.hom
     naturality := fun (n m : Pairs C.carrier X) f => f.w },
    isBimoduleTransformation_of_right _ fun (n : Pairs C.carrier X) d => by
      change (X ◁ 𝟙 (n.left ⊗ d) ≫ (α_ X n.left d).inv) ≫ n.hom ▷ d =
        ((α_ X n.left d).inv ≫ n.hom ▷ d) ≫ 𝟙 _
      simp⟩

section Regular

variable {M N : FinBimodCat k (FinTensorCat.vect k) C} {f g : M ⟶ N}

/-- Natural cells between composites with the 1-morphisms out of the regular module category that
are compatible with its endomorphisms come from a cell. -/
theorem exists_app_eq_of_leftMul
    (a : ∀ (v : vectRegular C ⟶ M) (c : (vectRegular C).carrier),
      f.toFunctor.obj (v.toFunctor.obj c) ⟶ g.toFunctor.obj (v.toFunctor.obj c))
    (h₁ : ∀ {v v' : vectRegular C ⟶ M} (φ : v ⟶ v') (c : (vectRegular C).carrier),
      f.toFunctor.map (φ.1.app c) ≫ a v' c = a v c ≫ g.toFunctor.map (φ.1.app c))
    (h₂ : ∀ (v : vectRegular C ⟶ M) {c d : (vectRegular C).carrier} (q : c ⟶ d),
      f.toFunctor.map (v.toFunctor.map q) ≫ a v d = a v c ≫ g.toFunctor.map (v.toFunctor.map q))
    (h₃ : ∀ (v : vectRegular C ⟶ M) (c : (vectRegular C).carrier) (d : C.carrier),
      f.toFunctor.map (δᵣ v.toFunctor c d) ≫ δᵣ f.toFunctor _ d ≫ a v c ⊵ᵣ d =
        a v (c ⊙ᵣ d) ≫ g.toFunctor.map (δᵣ v.toFunctor c d) ≫ δᵣ g.toFunctor _ d)
    (hm : ∀ (c : C.carrier) (v : vectRegular C ⟶ M),
      a (leftMul c ≫ v) (regularUnit C) = a v (c ⊗ 𝟙_ C.carrier : C.carrier)) :
    ∃ η : f ⟶ g, ∀ v c, η.1.app (v.toFunctor.obj c) = a v c := by
  let u := regularUnit C
  let ev := evalAt M u
  let v (y : M.carrier) : vectRegular C ⟶ M := ev.objPreimage y
  let i (y : M.carrier) : (v y).toFunctor.obj u ≅ y := ev.objObjPreimageIso y
  let η (y : M.carrier) : f.toFunctor.obj y ⟶ g.toFunctor.obj y :=
    f.toFunctor.map (i y).inv ≫ a (v y) u ≫ g.toFunctor.map (i y).hom
  have e₁ (w : vectRegular C ⟶ M) : η (w.toFunctor.obj u) = a w u := by
    obtain ⟨φ, hφ⟩ := ev.map_surjective (i (w.toFunctor.obj u)).hom
    have h := h₁ φ u
    rw [show φ.1.app u = (i (w.toFunctor.obj u)).hom from hφ] at h
    rw [← cancel_epi (f.toFunctor.map (i (w.toFunctor.obj u)).hom), h]
    simp [η, ← f.toFunctor.map_comp_assoc]
  have hη {y y' : M.carrier} (q : y ⟶ y') :
      f.toFunctor.map q ≫ η y' = η y ≫ g.toFunctor.map q := by
    obtain ⟨φ, hφ⟩ := ev.map_surjective ((i y).hom ≫ q ≫ (i y').inv)
    have h := h₁ φ u
    rw [show φ.1.app u = (i y).hom ≫ q ≫ (i y').inv from hφ] at h
    calc f.toFunctor.map q ≫ η y' = f.toFunctor.map (i y).inv ≫
          (f.toFunctor.map ((i y).hom ≫ q ≫ (i y').inv) ≫ a (v y') u) ≫
            g.toFunctor.map (i y').hom := by simp [η]
      _ = η y ≫ g.toFunctor.map q := by rw [h]; simp [η]
  have e₂ (w : vectRegular C ⟶ M) (c : (vectRegular C).carrier) :
      η (w.toFunctor.obj c) = a w c := by
    let c₀ : C.carrier := c
    let r : (vectRegular C).carrier := (c₀ ⊗ 𝟙_ C.carrier : C.carrier)
    let q : r ⟶ c := (ρ_ c₀).hom
    have : IsIso q := (ρ_ c₀).isIso_hom
    have h : η (w.toFunctor.obj r) = a w r := (e₁ (leftMul c ≫ w)).trans (hm c₀ w)
    rw [← cancel_epi (f.toFunctor.map (w.toFunctor.map q)), hη, h₂, h]
  have e₃ (w : vectRegular C ⟶ M) (d : C.carrier) :
      δᵣ f.toFunctor (w.toFunctor.obj u) d ≫ η (w.toFunctor.obj u) ⊵ᵣ d =
        η (w.toFunctor.obj u ⊙ᵣ d) ≫ δᵣ g.toFunctor (w.toFunctor.obj u) d := by
    have : IsIso (δᵣ w.toFunctor u d) := (orbitIso u w d).isIso_hom
    have h := h₃ w u d
    rw [← e₂, ← e₂, ← reassoc_of% (hη (δᵣ w.toFunctor u d)), cancel_epi] at h
    exact h
  refine ⟨⟨{ app := η, naturality := fun _ _ q => hη q },
    isBimoduleTransformation_of_right _ fun y d => ?_⟩, e₂⟩
  change δᵣ f.toFunctor y d ≫ η y ⊵ᵣ d = η (y ⊙ᵣ d) ≫ δᵣ g.toFunctor y d
  rw [← cancel_epi (f.toFunctor.map ((i y).hom ⊵ᵣ d)), δᵣ_naturality_left_assoc,
    ← MonoidalRightAction.comp_actionHomLeft, hη, MonoidalRightAction.comp_actionHomLeft,
    reassoc_of% (e₃ (v y) d), reassoc_of% (hη ((i y).hom ⊵ᵣ d)), δᵣ_naturality_left]

end Regular

section Arrow

variable {M N : FinBimodCat k (FinTensorCat.vect k) C} {f g : M ⟶ N} {X : C.carrier}

/-- A morphism out of the value of a right exact functor at a triple is determined on its free part
and on its second end. -/
theorem hom_ext_of_ends {n : bimodule X ⟶ N} {t : Pairs C.carrier X} {z : N.carrier}
    {x y : n.toFunctor.obj t ⟶ z}
    (h₀ : n.toFunctor.map (freeTo X t) ≫ x = n.toFunctor.map (freeTo X t) ≫ y)
    (h₁ : n.toFunctor.map (inclTo X t) ≫ x = n.toFunctor.map (inclTo X t) ≫ y) : x = y := by
  obtain ⟨-, -, hp⟩ := n.isRightExactLinear
  exact ((isPushout_freeTo X t).map n.toFunctor).hom_ext h₀ h₁

/-- A separator determines the morphisms out of the values of a right exact functor. -/
theorem hom_ext_of_isSeparator (hX : IsSeparator X) {G : C.carrier ⥤ N.carrier}
    (hG : IsRightExactLinear k G) {c : C.carrier} {z : N.carrier} {x y : G.obj c ⟶ z}
    (h : ∀ r : X ⟶ c, G.map r ≫ x = G.map r ≫ y) : x = y := by
  have := C.isFiniteAbelian
  have hN := N.isFiniteAbelian
  have : HasFiniteColimits N.carrier := by
    obtain ⟨abN, -⟩ := hN.abelian
    infer_instance
  have : G.IsLeftAdjoint := hG.isLeftAdjoint hN.finite_hom
  refine ((Adjunction.ofIsLeftAdjoint G).homEquiv _ _).injective
    ((isSeparator_def X).1 hX _ _ fun r => ?_)
  rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_left, h]

variable (hX : IsSeparator X) (ψ : ∀ n : bimodule X ⟶ M, n ≫ f ⟶ n ≫ g)
  (hψ : ∀ {n n' : bimodule X ⟶ M} (φ : n ⟶ n'), φ ▷ f ≫ ψ n' = ψ n ≫ φ ▷ g)

include hX hψ in
/-- Natural cells between composites with the 1-morphisms out of the arrow module come from a
cell. -/
theorem exists_whiskerLeft_eq_of_bimodule : ∃ η : f ⟶ g, ∀ n, n ◁ η = ψ n := by
  let p (n : bimodule X ⟶ M) (t : Pairs C.carrier X) :
      f.toFunctor.obj (n.toFunctor.obj t) ⟶ g.toFunctor.obj (n.toFunctor.obj t) := (ψ n).1.app t
  have hp₁ {n n' : bimodule X ⟶ M} (φ : n ⟶ n') (t : Pairs C.carrier X) :
      f.toFunctor.map (φ.1.app t) ≫ p n' t = p n t ≫ g.toFunctor.map (φ.1.app t) :=
    congrArg (fun θ => θ.1.app t) (hψ φ)
  have hp₂ (n : bimodule X ⟶ M) {t t' : Pairs C.carrier X} (q : t ⟶ t') :
      f.toFunctor.map (n.toFunctor.map q) ≫ p n t' = p n t ≫ g.toFunctor.map (n.toFunctor.map q) :=
    (ψ n).1.naturality q
  have hp₃ (n : bimodule X ⟶ M) (t : (bimodule X).carrier) (d : C.carrier) :
      f.toFunctor.map (δᵣ n.toFunctor t d) ≫ δᵣ f.toFunctor _ d ≫ p n t ⊵ᵣ d =
        p n (t ⊙ᵣ d) ≫ g.toFunctor.map (δᵣ n.toFunctor t d) ≫ δᵣ g.toFunctor _ d :=
    (Category.assoc _ _ _).symm.trans ((ψ n).2.2 t d)
  let a (v : vectRegular C ⟶ M) (c : (vectRegular C).carrier) :
      f.toFunctor.obj (v.toFunctor.obj c) ⟶ g.toFunctor.obj (v.toFunctor.obj c) :=
    p (fstHom X ≫ v) ((free X).obj c)
  let b (v : vectRegular C ⟶ M) (c : (vectRegular C).carrier) :
      f.toFunctor.obj (v.toFunctor.obj c) ⟶ g.toFunctor.obj (v.toFunctor.obj c) :=
    p (sndHom X ≫ v) ((incl X).obj c)
  have ha₁ {v v' : vectRegular C ⟶ M} (φ : v ⟶ v') (c : (vectRegular C).carrier) :
      f.toFunctor.map (φ.1.app c) ≫ a v' c = a v c ≫ g.toFunctor.map (φ.1.app c) :=
    hp₁ (fstHom X ◁ φ) ((free X).obj c)
  have hb₁ {v v' : vectRegular C ⟶ M} (φ : v ⟶ v') (c : (vectRegular C).carrier) :
      f.toFunctor.map (φ.1.app c) ≫ b v' c = b v c ≫ g.toFunctor.map (φ.1.app c) :=
    hp₁ (sndHom X ◁ φ) ((incl X).obj c)
  have ha₂ (v : vectRegular C ⟶ M) {c d : (vectRegular C).carrier} (q : c ⟶ d) :
      f.toFunctor.map (v.toFunctor.map q) ≫ a v d = a v c ≫ g.toFunctor.map (v.toFunctor.map q) :=
    hp₂ (fstHom X ≫ v) ((free X).map q)
  have hb₂ (v : vectRegular C ⟶ M) {c d : (vectRegular C).carrier} (q : c ⟶ d) :
      f.toFunctor.map (v.toFunctor.map q) ≫ b v d = b v c ≫ g.toFunctor.map (v.toFunctor.map q) :=
    hp₂ (sndHom X ≫ v) ((incl X).map q)
  have key {y : M.carrier} {x x' : f.toFunctor.obj y ⟶ g.toFunctor.obj y} {m : y ⟶ y}
      (hm : m = 𝟙 y) (h : f.toFunctor.map m ≫ x' = x ≫ g.toFunctor.map m) : x' = x := by
    subst hm
    simpa using h
  have ha₃ (v : vectRegular C ⟶ M) (c : (vectRegular C).carrier) (d : C.carrier) :
      f.toFunctor.map (δᵣ v.toFunctor c d) ≫ δᵣ f.toFunctor _ d ≫ a v c ⊵ᵣ d =
        a v (c ⊙ᵣ d) ≫ g.toFunctor.map (δᵣ v.toFunctor c d) ≫ δᵣ g.toFunctor _ d := by
    have h := hp₃ (fstHom X ≫ v) ((free X).obj c) d
    have e : δᵣ (fstHom X ≫ v).toFunctor ((free X).obj c) d = δᵣ v.toFunctor c d :=
      (congrArg (· ≫ _) (v.toFunctor.map_id _)).trans (Category.id_comp _)
    have e' : p (fstHom X ≫ v) ((free X).obj c ⊙ᵣ d) = a v (c ⊙ᵣ d) :=
      key (v.toFunctor.map_id _) (hp₂ (fstHom X ≫ v) (freeActIso X c d).hom)
    rw [e, e'] at h
    exact h
  have hb₃ (v : vectRegular C ⟶ M) (c : (vectRegular C).carrier) (d : C.carrier) :
      f.toFunctor.map (δᵣ v.toFunctor c d) ≫ δᵣ f.toFunctor _ d ≫ b v c ⊵ᵣ d =
        b v (c ⊙ᵣ d) ≫ g.toFunctor.map (δᵣ v.toFunctor c d) ≫ δᵣ g.toFunctor _ d := by
    have h := hp₃ (sndHom X ≫ v) ((incl X).obj c) d
    have e : δᵣ (sndHom X ≫ v).toFunctor ((incl X).obj c) d = δᵣ v.toFunctor c d :=
      (congrArg (· ≫ _) (v.toFunctor.map_id _)).trans (Category.id_comp _)
    have e' : p (sndHom X ≫ v) ((incl X).obj c ⊙ᵣ d) = b v (c ⊙ᵣ d) :=
      key (v.toFunctor.map_id _) (hp₂ (sndHom X ≫ v) (inclActIso X c d).hom)
    rw [e, e'] at h
    exact h
  let u := regularUnit C
  have hab (v : vectRegular C ⟶ M) (c : C.carrier) :
      a (leftMul X ≫ v) c = b v (X ⊗ c : C.carrier) := by
    have e₁ : p (sndHom X ≫ v) ((free X).obj c) = b v (X ⊗ c : C.carrier) :=
      key (v.toFunctor.map_id _) (hp₂ (sndHom X ≫ v) (inclToFree X c))
    have e₂ : p (sndHom X ≫ v) ((free X).obj c) = a (leftMul X ≫ v) c :=
      key ((Category.id_comp _).trans (v.toFunctor.map_id _))
        (hp₁ ((α_ (fstHom X) (leftMul X) v).inv ≫ arrowTo X ▷ v) ((free X).obj c))
    exact e₂.symm.trans e₁
  have hm (c : C.carrier) (v : vectRegular C ⟶ M) :
      a (leftMul c ≫ v) u = b v (c ⊗ 𝟙_ C.carrier : C.carrier) := by
    refine hom_ext_of_isSeparator hX (G := tensorRight (𝟙_ C.carrier) ⋙ v.toFunctor ⋙ f.toFunctor)
      ((C.tensor_bilinear.2 _).comp (v.isRightExactLinear.comp f.isRightExactLinear)) fun r => ?_
    refine (ha₁ (leftMulMap r ▷ v) u).trans ?_
    rw [hab]
    exact (hb₂ v (c := (X ⊗ 𝟙_ C.carrier : C.carrier)) (d := (c ⊗ 𝟙_ C.carrier : C.carrier))
      (r ▷ 𝟙_ C.carrier : (X ⊗ 𝟙_ C.carrier : C.carrier) ⟶ c ⊗ 𝟙_ C.carrier)).symm
  have hu (v : vectRegular C ⟶ M) : a v u = b v u := by
    let r : (vectRegular C).carrier := (𝟙_ C.carrier ⊗ 𝟙_ C.carrier : C.carrier)
    let q : r ⟶ u := (λ_ (𝟙_ C.carrier)).hom
    have : IsIso q := (λ_ (𝟙_ C.carrier)).isIso_hom
    have h := ha₁ (leftMulOne C ▷ v ≫ (Bicategory.leftUnitor v).hom) u
    rw [show (leftMulOne C ▷ v ≫ (Bicategory.leftUnitor v).hom).1.app u = v.toFunctor.map q from
      Category.comp_id _, hm] at h
    exact (cancel_epi (f.toFunctor.map (v.toFunctor.map q))).1 (h.trans (hb₂ v q).symm)
  have hab' (v : vectRegular C ⟶ M) (c : (vectRegular C).carrier) : a v c = b v c := by
    let c₀ : C.carrier := c
    let q : u ⊙ᵣ c₀ ⟶ c := (λ_ c₀).hom
    have : IsIso q := (λ_ c₀).isIso_hom
    have h₁ : IsIso (δᵣ v.toFunctor u c₀) := (orbitIso u v c₀).isIso_hom
    have h₂ : IsIso (δᵣ g.toFunctor (v.toFunctor.obj u) c₀) := inferInstance
    have h := (ha₃ v u c₀).symm.trans
      ((congrArg (fun t => _ ≫ _ ≫ t ⊵ᵣ c₀) (hu v)).trans (hb₃ v u c₀))
    rw [cancel_mono] at h
    rw [← cancel_epi (f.toFunctor.map (v.toFunctor.map q)), ha₂, hb₂, h]
  obtain ⟨η, hη⟩ := exists_app_eq_of_leftMul a ha₁ ha₂ ha₃ fun c v => (hm c v).trans (hab' v _).symm
  refine ⟨η, fun n => BimoduleFunctor.hom_ext (NatTrans.ext (funext fun t => ?_))⟩
  change η.1.app (n.toFunctor.obj t) = p n t
  have h₀ (c : C.carrier) : η.1.app (n.toFunctor.obj ((free X).obj c)) = p n ((free X).obj c) := by
    refine (hη (freeHom X ≫ n) c).trans (key ?_ (hp₁
      ((α_ (fstHom X) (freeHom X) n).inv ≫ fstFreeTo X ▷ n ≫ (Bicategory.leftUnitor n).hom)
        ((free X).obj c))).symm
    exact (Category.id_comp _).trans ((Category.comp_id _).trans (n.toFunctor.map_id _))
  have h₁ (c : C.carrier) : η.1.app (n.toFunctor.obj ((incl X).obj c)) = p n ((incl X).obj c) := by
    refine ((hη (inclHom X ≫ n) c).trans (hab' _ _)).trans (key ?_ (hp₁
      ((α_ (sndHom X) (inclHom X) n).inv ≫ sndInclTo X ▷ n ≫ (Bicategory.leftUnitor n).hom)
        ((incl X).obj c))).symm
    have e : inclTo X ((incl X).obj c) = 𝟙 _ :=
      CommaMorphism.ext ((isZero_zero C.carrier).eq_of_src _ _) rfl
    exact (Category.id_comp _).trans ((Category.comp_id _).trans
      ((congrArg n.toFunctor.map e).trans (n.toFunctor.map_id _)))
  refine hom_ext_of_ends (n := n ≫ f) ?_ ?_
  · refine (η.1.naturality (n.toFunctor.map (freeTo X t))).trans (Eq.trans ?_ (hp₂ n _).symm)
    exact congrArg (· ≫ _) (h₀ _)
  · refine (η.1.naturality (n.toFunctor.map (inclTo X t))).trans (Eq.trans ?_ (hp₂ n _).symm)
    exact congrArg (· ≫ _) (h₁ _)

omit hX hψ ψ in
/-- A cell is determined by its composites with the 1-morphisms out of the arrow module. -/
theorem eq_of_whiskerLeft_bimodule {η θ : f ⟶ g} (h : ∀ n : bimodule X ⟶ M, n ◁ η = n ◁ θ) :
    η = θ := by
  refine BimoduleFunctor.hom_ext (NatTrans.ext (funext fun y => ?_))
  let ev := evalAt M (regularUnit C)
  let i : (ev.objPreimage y).toFunctor.obj (regularUnit C) ≅ y := ev.objObjPreimageIso y
  rw [← cancel_epi (f.toFunctor.map i.hom), η.1.naturality, θ.1.naturality]
  exact congrArg (· ≫ _) (congrArg (fun t => t.1.app ((free X).obj (𝟙_ C.carrier)))
    (h (fstHom X ≫ ev.objPreimage y)))

end Arrow

/-- The arrow module of a separator detects the bimodule transformations. -/
theorem detectsCells_bimodule {X : C.carrier} (hX : IsSeparator X) :
    DetectsCells (bimodule (k := k) X) where
  full M N := ⟨fun {f g} ψ => by
    obtain ⟨η, hη⟩ := exists_whiskerLeft_eq_of_bimodule hX (f := f) (g := g) ψ.app
      fun φ => ψ.naturality φ
    exact ⟨η, NatTrans.ext (funext hη)⟩⟩
  faithful M N := ⟨fun {f g η θ} h =>
    eq_of_whiskerLeft_bimodule fun n => congrArg (fun ψ => ψ.app n) h⟩

end TensorCat.LabelTransport
